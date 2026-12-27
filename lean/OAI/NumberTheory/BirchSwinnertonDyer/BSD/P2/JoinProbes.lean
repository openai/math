module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Join.JoinWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Duet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Probe operators on an arithmetic join

The transported rulers via the two spectator identifications
have probe actions descending through the seam quotients.
Thus the laws needed in the curve diagonal arguments survive
on the joined wire, including probe commutations.

We also record that vanishing at rational depths descends
on the images of tensor bands, and a pullback rule.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM Diagonal
open Sheet

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
  {W : Wire C} {P : Pencil} {a : ℚ}

namespace Sheet.Image

variable {D : Type*} [Category* D] [Abelian D] [Length D] [Length.Complete D]
  {V : Wire D} {r : ℝ} (E : W.Image V r) (hr : 0 < r) (X : Ruler P a W)

/-- Spectating one ruler. -/
def ruler (hr : 0 < r) (X : Ruler P a W) : Ruler P a V where
  arith := X.arith
  land := X.land
  pos := X.pos
  jet p x := E.score (X.jet p x)
  full p x := by rw [level_score, X.full, E.part_top]
  pull h x t := by rw [level_score, ← E.part_pull_incl h,X.pull,level_score]
  u := X.u
  factor := r * X.factor
  factor_pos := mul_pos hr X.factor_pos
  len := E.lengths X.len
  displays p := (E.portrait (J := fun p _ => X.jet p) ⟨X.len,fun h _ => X.pull h,X.displays⟩).displays p

private lemma transfer {p q} (f : W.obj p ⟶ W.obj q) {x t}
    (h : ∀ y, W.emb q (ap f y) ∈ X.deep x t) (z) :
    V.emb q (ap (E.map f) z) ∈ (E.ruler hr X).deep x t := by
  have he : imageSubobject f ≤ (X.jet q x).level t := by
    rw [FM.le_iff]
    intro y hy
    obtain ⟨_,rfl⟩ := (mem_imageSubobject ..).mp hy
    rw [← X.emb_mem_deep]
    apply h
  rw [Ruler.emb_mem_deep]
  change _ ∈ E.part ((X.jet q x).level t)
  apply FM.mem_of_le (E.monotone_part he)
  rw [part_image,mem_imageSubobject]
  exact ⟨_,rfl⟩

lemma map_probe (k : Card P a) (p) :
    E.map (X.cost k p).restrict = ((E.ruler hr X).cost k p).restrict := by
  apply ap_ext; intro z; apply V.emb_injective
  rw [emb_ap_restrict]
  symm
  apply Ruler.probe_eq
  · have hp : p ≤ p + k.fee := le_add_of_nonneg_right k.nonneg
    rw [← V.emb_incl hp, ← E.map_incl hp, ← _root_.map_sub, ← ap_sub, ← E.map_sub]
    apply E.transfer
    intro y
    rw [ap_sub, _root_.map_sub, W.emb_incl, emb_ap_restrict]
    exact X.sub_probe k _
  · rw [Ruler.mem_van]
    intro x
    apply E.transfer
    intro y
    rw [emb_ap_restrict]
    exact (X.mem_van ..).mp (X.probe_van k _) x

end Sheet.Image

namespace Join

attribute [local instance 2000] Preorder.smallCategory

variable [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C]
  {r : ℝ} (J : Join W r)

omit [Length.Multiplicative C] in
include J in
private lemma pos (X : Ruler P a W) : 0 < r := by
  have he : X.factor = r := by
    simpa using (X.len Pole.H).symm.trans (J.lengths _)
  exact he ▸ X.factor_pos

def ruler (s : Side) (X : Ruler P a W) : Ruler P a J.wire :=
  (J.image s).ruler (J.pos X) X

lemma linked_probe (s : Side) (X : Ruler P a W) (k) :
    J.Linked (s.fst (X.probe k)) (s.snd (X.probe k)) ((J.ruler s X).probe k) :=
  J.linked_side s (X.cost k) ((J.ruler s X).cost k)
    ((J.image s).map_probe (J.pos X) X k)

variable {ι : Type*} {Q : ι → Pencil} {b : ι → ℚ}

@[expose] def rulers (s : Side) (A : Rulers Q b W) : Rulers Q b J.wire where
  ruler i := J.ruler s (A i)
  comm := by
    intro i j h k u
    apply (J.linked_probe s (A i) k).commute (J.linked_probe s (A j) u)
    · cases s
      · exact A.comm h k u
      · exact .one_left _
    · cases s
      · exact .one_left _
      · exact A.comm h k u

lemma linked_op [Fintype ι] (s : Side) (A : Rulers Q b W) (k) :
    J.Linked (s.fst (A.op k)) (s.snd (A.op k)) ((J.rulers s A).op k) := by
  apply cross.rel (fun f => J.Linked (s.fst f) (s.snd f))
  · cases s <;> exact J.linked_one
  · intro _ _ _ _ h h'
    cases s <;> exact h.mul h'
  · intro i _
    exact J.linked_probe s (A i) (k i)

@[expose] def duet (A : Rulers Q (fun _ => a) W) : Duet Q a J.wire where
  x := J.rulers .x A
  y := J.rulers .y A
  comm i j k u :=
    (J.linked_probe .x (A i) k).commute (J.linked_probe .y (A j) u)
      (.one_right _) (.one_left _)

lemma linked_duet [Fintype ι] (A : Rulers Q (fun _ => a) W) (k) :
    J.Linked (A.op (fun i => (k i).fst)) (A.op (fun i => (k i).snd)) ((J.duet A).op k) := by
  rw [(J.duet A).op_mul]
  exact (J.linked_op .y A _).mul (J.linked_op .x A _)

/-! ## Tensor bands after joining -/

abbrev center (m : Pole) := J.stage (J.spot m m)

@[expose] def ribbon {m} (X Y : ℕ → Subobject (W.obj m)) :
    Subobject (J.center m) :=
  J.U.cut (J.center m) (fun n => J.band n (m,m) (X n) (Y n))

variable {m p q : Pole} {X Y : ℕ → Subobject (W.obj m)}
  {z : El (J.center m)}

lemma ribbon_span (hz : z ∈ J.ribbon X Y)
    (hp : 0 ≤ p.width) (hq : 0 ≤ q.width)
    {A B : ℕ → Pole} (ha : ∀ n, A n ≤ m) (hb : ∀ n, B n ≤ m)
    (hpa : ∀ n, A n ≤ p + J.zH n)
    (hqb : ∀ n, B n ≤ q + J.zH n)
    (hx : ∀ n, X n ≤ W.cut (ha n))
    (hy : ∀ n, Y n ≤ W.cut (hb n)) :
    J.restrict (J.spot m m) z ∈ J.wire.span (p+q) := by
  let d : J.Box := ⟨fun n => (A n,B n),p,q,fun n => ⟨hpa n,hqb n⟩⟩
  have h : d ≤ J.spot m m := fun n => ⟨ha n,hb n⟩
  have he : J.ribbon X Y ≤ imageSubobject (J.up h) := by
    rw [J.up_eq, ← J.U.cut_image]
    exact J.U.cut_le _ (.of_forall fun n => J.band_image_inc n (h n) (hx n) (hy n))
  obtain ⟨x,rfl⟩ := (mem_imageSubobject ..).mp (FM.mem_of_le he hz)
  rw [J.restrict_up]
  exact J.restrict_mem hp hq (fun n => ⟨hpa n,hqb n⟩) x

variable {f g : W.Operator} {op : J.wire.Operator}

omit [Length.Multiplicative C] in
/-- Move on spots licensed by cost on both coordinates. -/
lemma moveSpots (h : License f g (m,m) (p,q)) :
    J.Move f g (J.spot m m) (J.spot p q) := fun _ => h

variable {J} in
lemma Linked.zero_iff {b d} (l : J.Linked f g op) (h : J.Move f g b d) (x) :
    op (J.restrict b x) = 0 ↔ x ∈ kernelSubobject (J.act h) := by
  rw [← l.comm h, ← map_zero (J.restrict d), (J.restrict_injective d).eq_iff,
    mem_kernelSubobject]

private lemma ribbon_zero (l : J.Linked f g op) (hz : z ∈ J.ribbon X Y)
    (h : License f g (m,m) (p,q))
    (hc : ∀ n, X n ≤ kernelSubobject h.x.restrict ∨ Y n ≤ kernelSubobject h.y.restrict) :
    op (J.restrict (J.spot m m) z) = 0 := by
  rw [l.zero_iff (J.moveSpots h)]
  refine FM.mem_of_le ?_ hz
  rw [act, ← J.U.cut_kernel]
  exact J.U.cut_le _ (.of_forall fun n => J.band_kernel n h (hc n))

variable (S : Ruler P a W) {x : P.Point} {t : ℚ}

omit [MonoidalCategory C] [TensorExact C] [Length.Multiplicative C] in
section

private lemma fee (k m) : Cost (S.probe k) (m + k.fee - m) := by
  simpa using S.cost k

private lemma kernel_probe (k) (h : Sends (S.probe k) m p) :
    kernelSubobject h.restrict = (S.jet m k.x).level k.t := by
  rw [FM.ext_iff]
  intro w
  rw [mem_kernelSubobject, ← W.emb_inj,map_zero,emb_ap_restrict,Ruler.probe_zero,
    Ruler.emb_mem_deep]

end


lemma ribbon_x (hz : z ∈ J.ribbon X Y)
    (h : ∀ n, X n ≤ (S.jet m x).level t) :
    J.restrict (J.spot m m) z ∈ (J.ruler .x S).deep x t := by
  obtain ⟨k,rfl,rfl⟩ := Card.exists_at S.land a x t
  have hc : License (S.probe k) 1 (m,m) (m+k.fee,m) :=
    ⟨fee S k m, Cost.one.mono (sub_nonneg.mpr le_rfl)⟩
  rw [← Ruler.probe_zero]
  apply J.ribbon_zero (J.linked_probe .x S k) hz hc
  intro n
  left
  exact (h n).trans (kernel_probe S k hc.x).ge

lemma ribbon_y (hz : z ∈ J.ribbon X Y)
    (h : ∀ n, Y n ≤ (S.jet m x).level t) :
    J.restrict (J.spot m m) z ∈ (J.ruler .y S).deep x t := by
  obtain ⟨k,rfl,rfl⟩ := Card.exists_at S.land a x t
  have hc : License 1 (S.probe k) (m,m) (m,m+k.fee) :=
    ⟨Cost.one.mono (sub_nonneg.mpr le_rfl), fee S k m⟩
  rw [← Ruler.probe_zero]
  apply J.ribbon_zero (J.linked_probe .y S k) hz hc
  intro n
  right
  exact (h n).trans (kernel_probe S k hc.y).ge


/-- If the first coordinate has sufficiently small arithmetic width, then on
the second coordinate vanishing pulls back. -/
lemma ribbon_y_pull (hz : z ∈ J.ribbon X Y)
    (hm : ∀ n, J.zH n ≤ m) (hx : ∀ n, X n ≤ W.cut (hm n))
    (hd : J.restrict (J.spot m m) z ∈ (J.ruler .y S).deep x t) :
    z ∈ J.ribbon X (fun n => Y n ⊓ (S.jet m x).level t) := by
  obtain ⟨k,rfl,rfl⟩ := Card.exists_at S.land a x t
  have hc : License 1 (S.probe k) (m,m) (m,m+k.fee) :=
    ⟨Cost.one.mono (sub_nonneg.mpr le_rfl), fee S k m⟩
  rw [← Ruler.probe_zero] at hd
  have hk := ((J.linked_probe .y S k).zero_iff (J.moveSpots hc) z).mp hd
  refine FM.mem_of_le ?_ ((FM.mem_inf ..).mpr ⟨hz,hk⟩)
  rw [act, ← J.U.cut_kernel,ribbon, ← J.U.cut_inf]
  apply J.U.cut_le
  refine .of_forall fun n => ?_
  rw [← kernel_probe S k hc.y]
  exact (J.inf_band_kernel (A:=(m,m)) (hm n) (J.width_zH n).le (hx n) _ hc).le

end Join
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
