module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Coil
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fork
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Whistle.Gale
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Crew.Squall
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Braid
import OAI.NumberTheory.Langlands.BlochKato.TP.RaiseBack

/-!
# From Coffee to turns and winds
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio ENV Filter Function
open Real (log exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}
variable {p : ℕ} [Fact p.Prime] {X : Warp E.R (Paint K)} {T : ENV.Staff X Unit}
    {L : Shader p Unit} (O : Coat L T)

variable {O} {S : Finset (Place ℚ)} {k : ℝ}
variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {q : Floor K}

local notation "today" => (Day.mk (K := K) (E := E) p X T)

namespace Coffee
open Fabric

variable (o : Coffee O q S k) (a : Orchestra X (Shader.square ℚ p 1) S)
    {x y : ℕ} {f : Flint K} {c b v : ℝ}
include o

lemma price (h : Hop f b c) (n : x ≠ y) (pay : k*f.b ≤ v) :
    O.Price S x y f.e c 0 b 0 f.l f.h f.b (toll K S x v) :=
  o.budget.price S f n h.source h.high h.lt pay

lemma early (h : f.b < c) (n : x ≠ y) :
    O.Price S x y f.e c 0 0 0 f.l f.h f.b (f.fee S k x) :=
  o.price ⟨le_rfl,h,mul_pos (Real.exp_pos _) (f.pos.trans h)⟩ n le_rfl

include a in
lemma scorch : Scorch today S k := by
  intro f b c h le x y n m
  have r := (o.crew.move_raise a (o.early h n) (o.early (h.trans_le le) n)
    (shift_plus le) (shift_plus le_rfl) m).eq
  have u : ((T.raise y 0 0 0 0).op m).cut
      (Set.empty_subset ({f.mark x y} : Set _)) = Op.id _ _ := by
    rw [o.crew.raise_self,Warp.CoOp.id_op,Op.cut,Op.restrict_id]
  rw [u,Op.putR_id] at r
  have s := congrArg (fun g => Op.cut g (f.sub x y)) r
  rw [Op.cut_putL,Op.cut_cut] at s
  simp only [Flint.ignite,Day.ferry,Day.ascend,Warp.CoOp.putR_op,Warp.CoOp.cut_op,
    ← Op.put_assoc]
  exact congrArg (Op.putR · _) s

include a in
lemma gimbal {r} (big : k ≤ r) (high : transferFee S (k*4) * 2 ≤ r) :
    Gimbal today S k r where
  big := o.budget.one
  bound := big
  float f _ _ n z _ p t v nv := o.toll_float f n z p t v nv 1
  sandwich y J := bun o.crew y J 1
  grant f _ _ h _ _ n := o.spin_grant f h n high
  via _ _ _ _ h h' l _ _ n _ _ t u :=
    o.crew.reverse a (o.price h n t) (o.price h' n.symm u) (shift_plus l) 1
  reset y _ _ p l _ pay :=
    ⟨_, round_free _ _ (o.crew.backDue_nn ..)
      (o.crew.back_raise y (shift_plus l) 1) (o.crew.raise_back y (shift_plus l) 1)
      ((o.budget.includes o.safe o.crew.pos y p l).trans (toll_mono y pay))⟩

include a in
lemma mirror : ∃ r, Mirror today S k r :=
  ⟨_, (o.gimbal a (le_max_left ..) (le_max_right ..)).mirror⟩

variable {g : Gauge K} {l h H : ℝ}

lemma late (r : Glare g l h H k c) (n : x ≠ y) :
    O.Price S y x g.F.flip g.δ 0 c 0 (-h) (-l) (exp h * H) (g.fee S y) :=
  o.price r.back n.symm (r.cheap.trans (half_le_self r.pos.le))

open Scale

include a in
lemma spin (Z : Zoom E) (A : Fabric Z.target.R (Paint K)) : Spin today A S k := by
  intro x y c J d n t g G l h H l' h' H' r s tri N v
  apply v.turn
  intro m
  have tree := t.tree g n r.sash
  have d := o.bulb y r.pos.le
  have roof := t.roof g G n r.sash s.sash tri (d.weft m)
  have w : Triad g.F.flip.flip t.f.e G.flip := by simpa using tri.swap
  have bk : Armor.Backed (X.F m) := fun _ => (o.base.woven m).reg
  exact ⟨roof, o.crew.triangle a (o.late r n) (o.price t.hop t.ne le_rfl)
    (o.late (g:=⟨g.δ,G⟩) s t.out) w m (bk.ringing tree Set.Subset.rfl)
    (tree.silent (d.woven m).toLoom)
    ((X.F m).covers_subset (t.sub_r g)) ((X.F m).covers_subset (t.sub_l g))
    (t.roof g G n r.sash s.sash tri (o.base.weft m))
    (Fabric.covers_subset _ (t.sub_r g)) (Fabric.covers_subset _ (t.sub_l g)) roof⟩

variable (w : Whistle S k c f g l h H) {u : FinPlace ℚ}

omit o [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma nailed (n : x ≠ y) (e : u.toPlace ∈ shore (gap f l h))
    {R : Type} [Ring R] {F : Fabric R (Paint K)} (ch : F.Chord) :
    Armor.Nailed F (w.coast x y ⟨_,e⟩) y u := by
  obtain ⟨r,_,t⟩ := w.guarded n ⟨_,e⟩
  refine ⟨r • Pin.base u.toPlace, ?_, t ch⟩
  intro z nz
  by_contra ne
  apply nz
  change r * Pin.base u.toPlace z = 0
  simp [ne]

include a

lemma hush (n : x ≠ y) (v : w.Shore) (bad : v.val ∈ S) (m) :
    w.OnNote o.pos today x y v m := by
  have r := w.toGlare
  refine w.bad_note n v bad m (o.silk y r.pos.le m) ?_ o.pos
  exact ⟨_, ((o.crew.move_matches a (o.price r.back n.symm r.cheap)
    (o.late r n) m).cut (g.sub x y ∅)).pay_eq (w.half y)⟩

variable {t : Bed (Pole K) (Seam K) ℝ} (house : House X p t)
include house

lemma chime (n : x ≠ y) (off : u.toPlace ∉ S)
    (e : u.toPlace ∈ shore (gap f l h)) (m) (storm : Armor.Cyclone (X.F m)) :
    w.OnNote o.pos today x y ⟨_,e⟩ m := by
  apply w.good_note
  obtain ⟨j,note,gap⟩ := w.drift off e
  have offset : Armor.Offset f.e g.F (j * logPrime u.p) := by
    intro z t ef gf
    simpa [Place.finite_period,u.q_rat,logPrime] using (gap z t ef gf).trans
      (by norm_num : (1:ℝ) ≤ 2)
  rw [note,u.q_rat,← Nat.cast_pow,natCast_zsmul]
  have r := w.toGlare
  exact o.crew.wind a house o.safe (fun _ => by simp only [Shader.square_apply,zpow_one])
    (o.early w.affordable n) (o.late r n) (shift_plus r.pos.le) (toll_nn y r.pos.le)
    off j offset storm ((o.bulb y r.pos.le).woven m).covered
    (nailed w n e (o.chord m)) (nailed w n e (o.silk y r.pos.le m))
    (covers_subset _ (w.left ..)) (covers_subset _ (w.right ..))
    (covers_subset _ (w.left ..)) (covers_subset _ (w.right ..))

lemma twirl (storm : ∀ m, Armor.Cyclone (X.F m)) : Twirl today S k := by
  intro c f g _ _ _ w _ x y n _ v m
  by_cases h : v.val ∈ S
  · exact o.hush a w n v h m
  obtain ⟨v,e⟩ := v
  cases v with
  | infinite => exact (h (o.safe.arch _)).elim
  | finite u => exact o.chime a w house n (u:=u) h e m (storm m)

end Coffee

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
