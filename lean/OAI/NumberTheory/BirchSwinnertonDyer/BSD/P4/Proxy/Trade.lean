module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Roll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Gears
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Trading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.TameAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Press
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.VoucherAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial.Matrix

/-!
# Friction — Deck mask losses

Each bit of the discrepancy between A and B is a mask-difference
with rank controlled by coupling. We can afford the O(D n) bits
of deck coefficients. Gives short-vs-long comparison.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.P4.Proxy
open P2 P3 Columns Hol _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix

open Log

section

variable {R : Realization} [R.World] {x d e f : ℝ} {k l : Pole}
  {a b : Tone (R.sWire x) arch}

structure Thin (d : ℝ) (k : Pole) (a : Tone (R.sWire x) arch) (e : ℝ) : Prop where
  paid : Paid k a
  le {S T : Pane arch} (hm : S.CanMove k T) (hd : ∀ y : PlaceOver arch, S.depth y.lab ≤ d) :
    R.rankA.raw (S.transport T a).raw ≤ e

namespace Thin

lemma mono (h : Thin d k a e) (l : e ≤ f) : Thin d k a f :=
  ⟨h.paid, fun hm hd => (h.le hm hd).trans l⟩

lemma zero : Thin d k (0 : Tone (R.sWire x) arch) 0 where
  paid := .zero
  le hm _ := by rw [Pane.transport_zero (R.binary_sWire _) hm.sub]; simp

lemma add (h : Thin d k a e) (g : Thin d k b f) : Thin d k (a+b) (e+f) where
  paid := h.paid.add g.paid
  le hm hd := by
    rw [Pane.transport_add (R.binary_sWire _) (h.paid.allows hm) (g.paid.allows hm),
      Proj.Hom.raw_add]
    exact (R.rankA.raw_add_le ..).trans (add_le_add (h.le hm hd) (g.le hm hd))


lemma sum {ι : Type*} [Fintype ι] {a : ι → Tone (R.sWire x) arch}
    (h : ∀ i, Thin d k (a i) e) : Thin d k (∑ i, a i) (Fintype.card ι * e) := by
  classical
  suffices ∀ s : Finset ι, Thin d k (∑ i ∈ s, a i) (∑ _ ∈ s, e) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

lemma right (h : Thin d k a e) (g : Paid l b) : Thin d (k+l) (a*b) e where
  paid := h.paid.mul g
  le hm hd := by
    rw [Pane.transport_mul (R.binary_sWire _) (h.paid.allows (canMove_after hm))
      (g.allows (canMove_translate _ _)), Proj.Hom.raw_comp]
    exact (R.rankA.raw_comp_le_right ..).trans
      (h.le (canMove_after hm) (by simpa using hd))

lemma left (h : Thin d l b e) (g : Paid k a) : Thin d (k+l) (a*b) e where
  paid := g.mul h.paid
  le hm hd := by
    rw [Pane.transport_mul (R.binary_sWire _) (g.allows (canMove_after hm))
      (h.paid.allows (canMove_translate _ _)), Proj.Hom.raw_comp]
    exact (R.rankA.raw_comp_le_left ..).trans (h.le (canMove_translate _ _) hd)

lemma zsmul (h : Thin d k a e) (z : ℤ) : Thin d k (z • a) e := by
  simpa [smul_mul_assoc] using h.left ((Paid.one (W := R.sWire x) (v := arch)).zsmul z)
end Thin
end


namespace Ink
variable {R : Realization} [R.World] {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
  {s : Matrix.Splitting i.matrix j.matrix} {M : Log.Shape} {H : ℕ} {q : Query}
  {c : C.ι} (t : Ink R s M H q c)


section deck
variable (σ : Bool)

abbrev Dye (X : Type) := t.FaceType σ → (t.U.panel σ).tag → X

def sweep : t.Dye σ ℤ →+ Tone (R.sWire q.x) arch where
  toFun f :=
    t.maskA σ (fun v r => f v (v.tagA r)) -
    t.maskB σ (fun v j => f v (v.tagB j))
  map_zero' := by
    refine LocallyConstant.ext fun _ => ?_
    change t.mixA σ 0 - t.mixB 0 = 0
    simp
  map_add' f g := by
    refine LocallyConstant.ext fun y => ?_
    let v := t.view σ y
    change t.mixA σ (f v ∘ v.tagA + g v ∘ v.tagA) -
      t.mixB (f v ∘ v.tagB + g v ∘ v.tagB) =
      (t.mixA σ (f v ∘ v.tagA) - t.mixB (f v ∘ v.tagB)) +
      (t.mixA σ (g v ∘ v.tagA) - t.mixB (g v ∘ v.tagB))
    rw [map_add,map_add]
    abel

lemma sweep_paid (f) : Paid t.fee (t.sweep σ f) :=
  (t.maskA_paid _ _).sub (t.maskB_paid _ _)

lemma sweep_zero {f : t.Dye σ ℤ} (z : ℤ)
    (h : ∀ y u, f (t.view σ y) u = z) : t.sweep σ f = 0 := by
  refine LocallyConstant.ext fun y => ?_
  let v := t.view σ y
  change t.mixA σ (f v ∘ v.tagA) - t.mixB (f v ∘ v.tagB) = 0
  rw [show f v ∘ v.tagA = z from funext fun _ => h y _,
    show f v ∘ v.tagB = z from funext fun _ => h y _, map_intCast, map_intCast, sub_self]


lemma bit (f : t.Dye σ Bool) :
    Thin (D t.n) t.fee (t.sweep σ (fun v u => (f v u).toNat)) (toll R t.n) where
  paid := t.sweep_paid σ _
  le {S T} hm hd := by
    let E := (slack t.n * (D t.n + 1)) • Pole.atBase arch
    have e : 0 ≤ E := smul_nonneg
      (mul_nonneg (slack_pos _).le (by linarith [D_pos t.n])) (Pole.atBase_nonneg _)
    have ew : E.width / R.b = toll R t.n := by simp [E,toll]
    rw [← ew]
    refine (R.mask_coupled q.x t.player.slot t.player.fit (t.L.admA σ) t.L.admB hm e ?_).2
    intro y _
    let v := t.view σ y
    let s := {u | f v u = true}
    refine ⟨v.tagA ⁻¹' s,v.tagB ⁻¹' s,slack t.n, ?_, ?_, ?_⟩
    · exact congrArg₂ (· - ·) (t.player.bit_a σ (f v ∘ v.tagA)) (t.player.bit_b (f v ∘ v.tagB))
    · have l : S.depth y.lab ≤ Hol.duration t.n :=
        (hd y).trans (by unfold Hol.duration; linarith [D_le_N t.n,D_pos t.n])
      exact Masks.Table.Coupled.mono ⟨ℂ, inferInstance, inferInstance, _, ArchSector.symm_norm_emb y,
        (t.matches_view σ y).coupled s⟩ l (t.fee_le _) le_rfl
    · simpa [E] using mul_le_mul_of_nonneg_left (add_le_add (hd y) (t.fee_le y)) (slack_pos t.n).le


lemma thin_bits (f : t.Dye σ ℤ) (a : ℤ) (n : ℕ)
    (h : ∀ y u, f (t.view σ y) u ∈ Set.Ico a (a+2^n)) :
    Thin (D t.n) t.fee (t.sweep σ f) (n * toll R t.n) := by
  induction n generalizing f with
  | zero =>
    rw [t.sweep_zero σ a, Nat.cast_zero,zero_mul]
    · exact .zero
    · intro y u
      have h' := h y u
      rw [Set.mem_Ico,pow_zero] at h'
      omega
  | succ n ih =>
    let b : t.Dye σ Bool := fun v u => decide (a+2^n ≤ f v u)
    let g : t.Dye σ ℤ := fun v u => (b v u).toNat
    have k : ∀ y u, (f - (2^n : ℤ) • g) (t.view σ y) u ∈ Set.Ico a (a+2^n) := by
      intro y u
      have h' := h y u
      rw [Set.mem_Ico,pow_succ] at h'
      rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply, Pi.smul_apply,smul_eq_mul,Set.mem_Ico]
      by_cases hy : a+2^n ≤ f (t.view σ y) u <;> simp [g,b,hy] <;> omega
    have e := (ih _ k).add ((t.bit σ b).zsmul ((2:ℤ)^n))
    rw [map_sub,map_zsmul,sub_add_cancel] at e
    rwa [Nat.cast_succ,add_mul,one_mul]


lemma thin_drift (k l) : Thin (D t.n) t.fee (t.drift σ k l) (t.k * toll R t.n) := by
  let z := ((t.m:ℕ) : ℤ)^H
  refine t.thin_bits σ (fun v u => v.toShort u k l) (-z) _ ?_
  intro y u
  obtain ⟨lo,hi⟩ := abs_le.mp (t.mirror_bound σ y u k l)
  have h : 2*z < 2^t.k := by unfold z; exact_mod_cast t.bits
  exact ⟨lo,hi.trans_lt (by change z < _; omega)⟩

end deck

lemma thin (a : A.ι) : Thin (D t.n) t.price (t.short a - t.long a) (error q) := by
  rw [t.diff_eq]
  exact (Thin.sum (fun σ => Thin.sum (fun k => Thin.sum (fun l =>
    (((t.thin_drift σ k l).left (t.leave_paid σ a k)).right (t.turn_paid σ l)).right
      (t.start_paid σ))))).mono (by simpa using t.loss)


open Real Factorial P2.Box

abbrev core (a : A.ι) :=
  t.lower ≫ t.T.transport q.S (t.short a)

lemma close (a : A.ι) :
    R.rankA.raw (((t.inc ≫ t.answer.F a).raw) - (t.core a).raw) ≤ error q := by
  change R.rankA.raw (t.inc ≫ t.project (t.fore a) - t.core a).raw ≤ _
  rw [t.inc_project, core, ← neg_sub, Proj.Hom.raw_neg, Rank.raw_neg, ← Preadditive.comp_sub,
    ← Pane.transport_sub (R.binary_sWire _) ((t.short_paid a).allows t.move)
      ((t.ribbon_paid (t.fore a)).allows t.move), Proj.Hom.raw_comp]
  exact (R.rankA.raw_comp_le_right ..).trans ((t.thin a).le t.move t.depth)

omit [R.World] in
lemma volume :
    (single (r := R.ref) q.x q.X).volume - (single (r := R.ref) q.x t.Y).volume ≤ error q := by
  refine le_trans ?_ t.little
  simp only [volume_single, ratio]
  rw [← sub_div]
  rw [show mass R.ref = R.b by simp]
  refine div_le_div_of_nonneg_right ?_ R.b_pos.le
  change max q.X.width 0 - max t.Y.width 0 ≤ _
  rw [Y, Pole.width_sub]
  have := slack_pos t.n
  have := t.width
  grind

lemma spill (q : Query) (r : ℝ) (hr : r ≤ error q) :
    r * log q.m ≤ exp (-q.v) / 4 := by
  calc
    _ ≤ (error q) * exp q.v :=
      mul_le_mul hr q.small (log_nonneg (by exact_mod_cast q.large.le))
        (by unfold error; positivity)
    _ = _ := by rw [error, exp_neg]; field_simp

/-- Price by lowering the wire, muting the long-short discrepancy, then paying for short. -/
lemma charge (a : A.ι) {x : ℝ}
    (h : Price q.m (t.core a).raw x ((exp (-q.v))^2)) :
    Price q.m (t.answer.F a).raw x (exp (-q.v)) := by
  have g := (Price.mute ((t.inc ≫ t.answer.F a).raw - (t.core a).raw) q.m q.large).mono
    le_rfl (spill _ _ (t.close a))
  have e := g.add h
  rw [sub_add_cancel, Proj.Hom.raw_comp, inc, R.sWire_go, zero_add] at e
  refine (Price.lower q.large _ e).mono le_rfl ?_
  refine (add_le_add (spill _ _ t.volume) le_rfl).trans ?_
  have b : exp (-q.v) ≤ 1/2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [q.one_le,add_one_le_exp q.v])
  nlinarith [exp_pos (-q.v)]

end BSD.P4.Proxy.Ink

end

/-!
# Trade — Trading on mask operators

* Costs of sums and products of slot actions.
* Arbitrary sectorwise masked integer weights in a table can be paid
  if they have jointly tame size.
-/

noncomputable section
namespace BSD.P4.Proxy
open P2 P3 Columns Hol _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix


open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World] {I : Type} {b : Budget I} {x : I → ℝ}

namespace Trade

variable {k : I → Pole} {w : ∀ i, Tone (R.sWire (x i)) arch}

def Single (k : Pole) {x : ℝ} (w : Tone (R.sWire x) arch) : Prop :=
  (∀ y : PlaceOver arch, k y.lab ≤ 1) ∧
  ∃ (s : PencilSlot) (I : Type) (_ : Fintype I) (T : Masks.Table s.P s.a I),
    s.P.Fit ∧ T.Admissible k ∧ ∀ y, ∃ A, w y = R.mask x s T A

lemma single (h : ∀ i, Single (k i) (w i)) : Trade b k w where
  paid i y := by
    obtain ⟨-,s,_,_,T,fit,adm,hw⟩ := h i
    obtain ⟨A,e⟩ := hw y
    rw [e]
    exact (R.mask_admits (x i) s fit adm A).atFee _
  good hs ht hm := by
    refine (R.good_transport_mask x (hs.width.add (.const _ _ 1))
      (.of_sm hs.width) (.of_sm ht.width) ?_).2
    intro i
    obtain ⟨le,s,_,_,T,fit,adm,hw⟩ := h i
    exact ⟨s,_,_,T,_,fit,adm,hm i,fun y _ => ⟨add_le_add (hs.eq i y).le (le y),hw y⟩⟩


def Pack (k : Pole) {x : ℝ} (w : Tone (R.sWire x) arch) (B : ℝ) : Prop :=
  ∃ u v : Fin ⌈|B|⌉₊ → Tone (R.sWire x) arch,
    w = ∑ j, (u j - v j) ∧ ∀ j, Single k (u j) ∧ Single k (v j)

lemma pack {B : I → ℝ} (hB : ScaledModerate b.v b.T B)
    (h : ∀ i, Pack (k i) (w i) (B i)) : Trade b k w := by
  choose u v e h using h
  let n i := ⌈|B i|⌉₊
  have hn : ScaledModerate b.v b.T (fun i => (n i : ℝ)) :=
    (hB.abs.add (.const _ _ 1)).of_le' fun i => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.ceil_lt_add_one (abs_nonneg _)).le
  let K := Σ i, Fin (n i)
  have hu : Trade (x := fun j : K => x j.1) (b.comp Sigma.fst)
      (fun j => k j.1) (fun j => u j.1 j.2) := single (fun _ => (h _ _).1)
  have hv : Trade (x := fun j : K => x j.1) (b.comp Sigma.fst)
      (fun j => k j.1) (fun j => v j.1 j.2) := single (fun _ => (h _ _).2)
  exact (many hn (fun i j => u i j - v i j) (hu.sub hv)).congr fun i => (e i).symm


def test (j : ℕ) (z : ℤ) : Bool := decide ((j : ℤ) < z)

lemma test_sum (n : ℕ) (z : ℤ) :
    ∑ j : Fin n, ((test j z).toNat : ℤ) = min (n:ℤ) (max z 0 : ℤ) := by
  induction n with
  | zero =>
    rw [Fintype.sum_empty]
    omega
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    by_cases h : (n:ℤ) < z <;> simp only [test,h] <;> simp <;> omega

lemma signed (n : ℕ) (z : ℤ) (h : |z| ≤ n) :
    ∑ j : Fin n, (((test j z).toNat : ℤ) - (test j (-z)).toNat) = z := by
  rw [Finset.sum_sub_distrib,test_sum,test_sum]
  rw [abs_le] at h
  omega


lemma pack_of_weights {V : Type} {x : ℝ} {k : Pole} (v : Local arch V)
    (mix : (I → ℤ) →+* Op (R.sWire x))
    (bit : ∀ f : V → I → Bool,
      Single k (v.map fun u => mix (fun i => (f u i).toNat)))
    {B : ℝ} (g : V → I → ℤ) (h : ∀ y i, |(g (v y) i : ℝ)| ≤ B) :
    Pack k (v.map fun u => mix (g u)) B := by
  let bitop (f : V → I → Bool) := v.map fun u => mix (fun i => (f u i).toNat)
  refine ⟨fun j => bitop (fun u i => test j (g u i)),
    fun j => bitop (fun u i => test j (-g u i)), ?_, fun _ => ⟨bit _,bit _⟩⟩
  symm
  refine LocallyConstant.ext fun y => ?_
  let f := g (v y)
  rw [local_sum_apply]
  change ∑ j : Fin ⌈|B|⌉₊, (mix (fun i => (test j (f i)).toNat)
    - mix (fun i => (test j (-f i)).toNat)) = mix f
  simp only [← map_sub, ← map_sum]
  refine congrArg mix (funext fun i => ?_)
  rw [Finset.sum_apply]
  exact signed _ _ (by exact_mod_cast (h y i).trans ((le_abs_self _).trans (Nat.le_ceil _)))

end Trade


namespace Ink
open Trade

variable {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
  {s : Matrix.Splitting i.matrix j.matrix} {M : Log.Shape} {H : ℕ}

section

variable {q : Query} {c : C.ι} (t : Ink R s M H q c) (σ : Bool)

lemma enter_pack (k) : Pack t.fee (t.enter σ k) (D t.n ^ H) := by
  refine pack_of_weights (t.view σ) (t.mixA σ) ?_ _ (fun y r => t.init_bound σ y r k)
  exact fun f => ⟨t.fee_le,t.player.slot,_,_,_,t.player.fit,t.L.admA σ,
    fun y => ⟨_,t.player.bit_a σ (f (t.view σ y))⟩⟩

lemma leave_pack (a k) : Pack t.fee (t.leave σ a k) (factor s * D t.n ^ H) := by
  refine pack_of_weights (t.view σ) t.mixB ?_ _ (fun y j => t.last_bound σ y j a k)
  exact fun f => ⟨t.fee_le,t.player.slot,_,_,_,t.player.fit,t.L.admB,
    fun y => ⟨_,t.player.bit_b (f (t.view σ y))⟩⟩

lemma start_single : Single t.fee (t.start σ) :=
  ⟨t.fee_le,t.player.slot,_,_,_,t.player.fit,t.L.admC,
    fun _ => ⟨{k | t.L.select k = σ},rfl⟩⟩

end


variable {q : I → Query} {c : C.ι} (t : ∀ r, Ink R s M H (q r) c)

lemma trade_short (hd : ScaledModerate b.v b.T (fun r => D (t r).n))
    (a : I → A.ι) :
    Trade (x := fun r => (q r).x) b (fun r => (t r).price) (fun r => (t r).short (a r)) := by
  have hx σ k : Trade (x := fun r => (q r).x) b (fun r => (t r).fee)
      (fun r => (t r).enter σ k) :=
    pack (hd.pow H) (fun r => (t r).enter_pack σ k)
  have hy σ k : Trade (x := fun r => (q r).x) b (fun r => (t r).fee)
      (fun r => (t r).leave σ (a r) k) :=
    pack ((ScaledModerate.const _ _ (factor s)).mul (hd.pow H))
      (fun r => (t r).leave_pack σ _ k)
  have hz σ : Trade (x := fun r => (q r).x) b (fun r => (t r).fee)
      (fun r => (t r).start σ) :=
    single (fun r => (t r).start_single σ)
  exact Trade.sum (fun σ => Trade.sum (fun k =>
    (((hy σ k).mul (hx σ k)).mul (hz σ)).mono (fun r => (t r).fee_triple)))


open Real Factorial Box

/-- Fixing relative budget makes short efficiently tame with linear log-radius. -/
lemma cost (hb₁ : b.v = 0) (hb₂ : ∀ r, b.T r = (q r).v)
    {k : ℝ} {e : ℕ} (hk : ∀ r, D (t r).n ≤ k * exp (q r).v ^ e) (a : I → A.ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r,
      Price (q r).m ((t r).answer.F (a r)).raw (exp (K*(q r).v)) (exp (-(q r).v)) := by
  have hm : ScaledModerate b.v b.T (fun r => exp (q r).v) := by
    apply ScaledModerate.of_exp
    exact (Poly.const _ 1).congr fun r => by
      rw [hb₂, scale, max_eq_right (q r).one_le, div_self]
      linarith [(q r).one_le]
  have hd := ((ScaledModerate.const _ _ k).mul (hm.pow e)).of_le'
    (fun r => (abs_of_pos (D_pos _)).le.trans (hk r))
  have hx : WidthOK b (fun r => (q r).X) :=
    hm.of_le' fun r => (abs_of_nonneg (posPart_nonneg _)).le.trans (sup_le (q r).wide (exp_pos _).le)
  have hy := hx.of_le fun r => (t r).le
  have hs : Level b (fun r => (q r).S) :=
    ⟨_, hm.of_le' (fun r => (abs_of_nonneg
      (Pole.width_nonneg (q r).S.depth_nonneg)).le.trans (q r).deep), fun r => (q r).level⟩
  have ht : Level b (fun r => (t r).T) := hs.translate _
  have good : R.plot.GoodOver b (fun r => (t r).core (a r)) :=
    ((R.tidy_sWire b _).pane_read hy (WidthOK.pane_iff.mpr ht.width)
      (fun r => (t r).below.fits)).comp
        ((trade_short t hd a).good ht hs (fun r => (t r).move))
  obtain ⟨K,hK,cheap⟩ := sharp (Fast.single _ hy)
    (Fast.single _ (WidthOK.pane_iff.mpr hs.width))
    (fun r => ((t r).core (a r)).raw) good hb₁ (fun r => (hb₂ r).symm ▸ (q r).one_le)
  exact ⟨K,hK,fun r => (t r).charge (a r) ((hb₂ r) ▸ cheap r _)⟩

end BSD.P4.Proxy.Ink

namespace BSD.P4.Proxy
open P2 _root_.CategoryTheory CategoryTheory Log

variable (R : Realization) [R.World]
  {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}

/-- Lift with no local hypotheses or leak conditions, given prints at zero test row. -/
public theorem printed_output
    (h : ∀ l, ∃ v, Prints B (lifts j (Pi.single l 1)) 0 v)
    (s : Matrix.Splitting i.matrix j.matrix) :
    Nonempty (Output R s) := by
  choose v hv using h
  choose M H k e he using fun l => (hv l).ink R s
  choose t ht using he
  refine ⟨⟨fun q l => (t l q).answer, fun l => ?_⟩⟩
  let b : Budget (Query × A.ι) := ⟨0, fun r => r.1.v⟩
  obtain ⟨K,hK,w⟩ := Ink.cost (b := b) (fun r => t l r.1)
    rfl (fun _ => rfl) (fun _ => ht _ _) (·.2)
  exact ⟨K,hK,fun q a => w (q,a)⟩

public theorem make_output
    (h : Coeff.Vouch i j) (s : Matrix.Splitting i.matrix j.matrix) :
    Nonempty (Output R s) := by
  obtain ⟨v⟩ := Coeff.vouch_iff.mp h
  exact printed_output R (fun l => ⟨_, v.prints l⟩) s

end BSD.P4.Proxy

end
end OAI.NumberTheory.BirchSwinnertonDyer
