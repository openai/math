module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Charge

/-!
## The splitting calculation on a literal canvas

At each finite degree, repeat one-coordinate bucket operators along
the spectator monomials. Apply them on difference tests and read scores
literally. This proves a convolution inequality, also gated by a jet
from another coordinate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal

open _root_.CategoryTheory CategoryTheory SharedCat Filter
open Canvas _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat

section

variable {Q : Pencil} {d : ℕ}

def expand (x : Q.HMon d → Qbar) : Q.USec :=
  ∑ n, x n • Q.uMon n.1

def little (d : ℕ) (L : Q.USec →ₗ[Qbar] Q.USec) : Matrix (Q.HMon d) (Q.HMon d) Qbar :=
  .of fun m n => (L (Q.uMon n.1)).uni m.1

lemma expand_uni (x : Q.HMon d → Qbar) : (expand x).uni = Q.inflate d x := by
  simp [expand,Pencil.inflate,Finsupp.smul_single]

lemma expand_sub (x y : Q.HMon d → Qbar) :
    expand (x-y) = expand x - expand y := by
  apply Sec.uni_injective
  simp [expand_uni]

lemma expand_pure (x : Q.HMon d → Qbar) : Q.At d (expand x) := by
  apply (Sec.pure_uni_iff (expand x) d).mp
  rw [expand_uni]
  exact Q.pure_inflate d x

lemma taylor_iff (x : Q.HMon d → Qbar) (y) (m) :
    (Q.taylor y d m).mulVec x = 0 ↔ (m : ℕ∞) ≤ (expand x).order () y := by
  rw [Q.taylor_mulVec_eq_zero_iff,Q.order_unit,Q.uExpansion_apply,expand_uni]

lemma expand_little (L : Q.USec →ₗ[Qbar] Q.USec) (x : Q.HMon d → Qbar) (h : Q.At d (L (expand x))) :
    expand ((little d L).mulVec x) = L (expand x) := by
  have eq : (little d L).mulVec x = fun m => (L (expand x)).uni m.1 := by
    funext m
    simp [little,Matrix.mulVec,dotProduct,expand,mul_comm]
  rw [eq]
  apply Sec.uni_injective
  rw [expand_uni,Q.inflate_of_pure d ((Sec.pure_uni_iff _ d).mpr h)]

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable (P : ι → Pencil) (a : ι → ℚ) (i : ι) (n : ℕ) (L : Unary (P i))

def repeatOn : Matrix (Box P a n) (Box P a n) Qbar :=
  block (split P a i n) (split P a i n) (little _ L)

lemma repeatOn_apply (z : Box P a n → Qbar) (m) :
    (repeatOn P a i n L).mulVec z m =
      (little _ L).mulVec (fun k => z (Function.update m i k)) (m i) := by
  rw [repeatOn,block_mulVec]
  simp only [split_update]
  rfl

lemma repeatOn_line (z : Box P a n → Qbar) (m) :
    (fun k => (repeatOn P a i n L).mulVec z (Function.update m i k)) =
      (little _ L).mulVec (fun k => z (Function.update m i k)) := by
  funext k
  simp [repeatOn_apply]

lemma repeatOn_other (j : ι) (hn : j ≠ i) (x : (P j).Point) (r) (z : Box P a n → Qbar)
    (hz : Vanish P (degrees P a n) j x r z) :
    Vanish P (degrees P a n) j x r ((repeatOn P a i n L).mulVec z) := by
  rw [vanish_iff] at *
  intro m
  let b := little (degrees P a n i) L
  have eq : (fun k => (repeatOn P a i n L).mulVec z (Function.update m j k)) =
      ∑ s, b (m i) s • (fun k => z (Function.update (Function.update m i s) j k)) := by
    funext k
    rw [repeatOn_apply]
    simp [Matrix.mulVec,dotProduct,b,Function.update_of_ne hn.symm,Function.update_comm hn]
  rw [eq]
  simp [Matrix.mulVec_sum,Matrix.mulVec_smul,hz]

lemma rows_cast (t : ℚ) : rows t n = ⌊(n.factorial : ℚ) * t⌋₊ := by
  have := congrArg Int.toNat (Rat.floor_cast (α:=ℝ) ((n.factorial : ℚ) * t))
  push_cast at this
  exact this

end

variable {B : Canvas} {P : ι → Pencil} {a : ι → ℚ} {q c d : Pole} {i : ι} {I : Index}

/-- Membership on a ledge, via a literal list at the smaller pole. -/
lemma in_ledge (hq : q.Valid B.F) (hd : d.Valid B.F) (hn : 0 ≤ d)
    (z : (B.obj P a q).Test I) :
    In z (ledge B P a q d) ↔
      ∃ x, BB (B.scale ι) B.F (q-d) x ∧ B.read P a q I x = z := by
  rw [ledge, roomCut, in_image]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,hx,rfl⟩ := roomRead_surj (hq.sub hd) y
    exact ⟨_,hx,(roomIncl_read (hq.sub hd) hq (sub_le_self _ hn) hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,roomIncl_read (hq.sub hd) hq (sub_le_self _ hn) hx⟩

/-- Extra gate preserved by one-coordinate operators. -/
def Stable (i : ι) (G : Subobject (B.obj P a q)) : Prop :=
  ∀ (I : Index) (x : Lists I (Box P a)) (L : ℕ → Unary (P i)),
    let y := run (fun n => repeatOn P a i n (L n)) x
    BB (B.scale ι) B.F q x → BB (B.scale ι) B.F q y →
      In (B.read P a q I x) G → In (B.read P a q I y) G

lemma stable_top : Stable i (⊤ : Subobject (B.obj P a q)) := by
  intro I x L y hx hy _
  simp

lemma stable_jet {j : ι} [(P j).IsArith] (hq : q.Valid B.F)
    (hj : j ≠ i) {z : (P j).Point} (hz : (P j).GoodPoint z B.F) (t) :
    Stable i ((B.jetScore P a q j z).level t) := by
  intro I x L y hx hy
  rw [in_jetScore hq hz hx, in_jetScore hq hz hy]
  intro h
  refine h.mono fun r hr => ?_
  rw [show y = _ from rfl,delta_run]
  exact repeatOn_other _ _ _ _ _ _ hj _ _ _ hr

lemma in_band [(P i).IsArith] {D : Pattern (P i)} (hq : q.Valid B.F)
    (hD : ∀ x ∈ D.support, (P i).GoodPoint x B.F)
    {z : Lists I (Box P a)} (hz : BB (B.scale ι) B.F q z) :
    In (B.read P a q I z) (band (B.jetScore P a q i) D) ↔
      ∀ x ∈ D.support, ∀ᶠ r in pairs (B.scale ι) I,
        Vanish P (degrees P a r.n) i x (rows (D x) r.n) (delta z r) := by
  rw [band_eq (canvas_full _ _ _ _ _), in_finset_inf]
  exact forall₂_congr fun x hx => in_jetScore hq (hD x hx) hz _


omit [Fintype ι] in
lemma repeatOn_bound {L : ℕ → Unary (P i)}
    (h : ∀ᶠ n in (B.scale ι).f, Pencil.Tints (L n) (degrees P a n i) B.F
      ((n.factorial:ℝ) • c + d)) :
    MatBound (B.scale ι) B.F c (fun n => repeatOn P a i n (L n)) := by
  have key : ∀ᶠ n in (B.scale ι).f, ∀ j k,
      let z := repeatOn P a i n (L n) j k
      z ∈ B.F.toIntermediateField ∧ ∀ v : AbsPlace,
      v.abs z ≤ Real.exp (n.factorial * c (.inl v) + d (.inl v)) := by
    filter_upwards [h] with n hn j k
    dsimp only [repeatOn]
    rcases block_entry (D:=Qbar) _ _ _ j k with e|e
    · rw [e]; simp [Real.exp_nonneg]
    · rw [e,little,Matrix.of_apply,Sec.uni_apply]
      exact ⟨(hn (k i)).level _,fun v => (Sec.abs_coeff_le ..).trans ((hn (k i)).bound v)⟩
  constructor
  · exact key.mono fun n hn jk => (hn jk.1 jk.2).1
  · intro v ε hε
    filter_upwards [key,(B.u.tendsto_factorial_real.atTop_mul_const hε).eventually
      (eventually_ge_atTop (d (.inl v)))] with n hn le jk
    exact ((hn jk.1 jk.2).2 v).trans (Real.exp_le_exp.mpr
      (show _ ≤ (n.factorial:ℝ) * (c (.inl v) + ε) from by rw [mul_add]; exact add_le_add_right le _))
  refine ⟨(c.finite_baseSupport.union d.finite_baseSupport).toFinset,?_⟩
  filter_upwards [key] with n hn jk v hv
  rw [Set.Finite.mem_toFinset] at hv
  have hc : c (.inl v) = 0 := by exact of_not_not fun ne => hv (.inl ⟨v,ne,rfl⟩)
  have hd : d (.inl v) = 0 := by exact of_not_not fun ne => hv (.inr ⟨v,ne,rfl⟩)
  simpa [hc,hd] using (hn jk.1 jk.2).2 v

variable {n : ℕ} {J : Type}

/-- One line of a coefficient array, as a section. -/
def aisle (i : ι) (m : Box P a n) : (Box P a n → Qbar) →ₗ[Qbar] (P i).USec where
  toFun z := expand fun k => z (Function.update m i k)
  map_add' := by intros; simp [expand,add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [expand,Finset.smul_sum,smul_smul]

omit [Fintype ι] in
lemma aisle_pure (m : Box P a n) (z) :
    (P i).At (degrees P a n i) (aisle i m z) := expand_pure _

lemma aisle_repeat (m : Box P a n) (z) (L : Unary (P i))
    (h : (P i).At (degrees P a n i) (L (aisle i m z))) :
    aisle i m ((repeatOn P a i n L).mulVec z) = L (aisle i m z) := by
  dsimp only [aisle,LinearMap.coe_mk,AddHom.coe_mk]
  rw [repeatOn_line]
  exact expand_little _ _ h

omit [Fintype ι] in
lemma aisle_ext {z w : Box P a n → Qbar}
    (h : ∀ m, aisle i m z = aisle i m w) : z = w := by
  funext m
  have e := congrArg (fun s => s.uni (m i).val) (h m)
  simpa [aisle,expand_uni,Pencil.inflate_hMon] using e

lemma read_via_sum [Fintype J] {z : Lists I (Box P a)} {w : J → Lists I (Box P a)}
    (hq : q.Valid B.F)
    (hz : BB (B.scale ι) B.F q z)
    (hw : ∀ j, BB (B.scale ι) B.F q (w j))
    (h : ∀ᶠ r in pairs (B.scale ι) I, (∑ j, delta (w j) r) = delta z r) :
    B.read P a q I z = ∑ j, B.read P a q I (w j) := by
  classical
  have key (s : Finset J) :
      BB (B.scale ι) B.F q (∑ j ∈ s, w j) ∧
      B.read P a q I (∑ j ∈ s, w j) = ∑ j ∈ s, B.read P a q I (w j) := by
    induction s using Finset.induction_on with
    | empty => simpa using And.intro BB.zero (roomRead_zero hq)
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj, ← ih.2]
      exact ⟨(hw j).add ih.1,roomRead_add hq (hw j) ih.1⟩
  rw [← (key Finset.univ).2]
  apply (roomRead_eq hq hz (key _).1).mpr
  rw [cost_sub_zero_iff_pairs]
  exact h.mono fun r hr => by symm; simpa [delta,Finset.sum_sub_distrib] using hr

variable [(P i).IsArith]

lemma in_band_iff {D : Pattern (P i)} (hq : q.Valid B.F)
    (hD : ∀ x ∈ D.support, (P i).GoodPoint x B.F)
    {z : Lists I (Box P a)} (hz : BB (B.scale ι) B.F q z) :
    In (B.read P a q I z) (band (B.jetScore P a q i) D) ↔
      ∀ᶠ r in pairs (B.scale ι) I,
        ∀ m, Realizes id r.n.factorial (aisle i m (delta z r)) D := by
  rw [in_band hq hD hz, ← eventually_all_finset]
  apply eventually_congr
  filter_upwards with r
  simp only [vanish_iff,taylor_iff,rows_cast]
  constructor
  · intro h m x
    by_cases hx : x ∈ D.support
    · exact h x hx m
    simp [Finsupp.notMem_support_iff.mp hx]
  · exact fun h x _ m => h m x

/-- Use one bucket decomposition, transferred to ordinary list reads. -/
private lemma literal {S : SplitSpec (P i)} (s : S.Ok)
    (hq : q.Valid B.F) (full : S.full.Valid B.F) (extra : S.extra.Valid B.F)
    {G : Subobject (B.obj P a q)} (hg : Stable i G)
    (left : ∀ x ∈ S.left.support, (P i).GoodPoint x B.F)
    (right : ∀ x ∈ S.right.support, (P i).GoodPoint x B.F)
    (need : ∀ x ∈ S.need.support, (P i).GoodPoint x B.F)
    (keep : ∀ x ∈ S.keep.support, (P i).GoodPoint x B.F)
    [Fintype J] {tags : J → Tag} {b : Pole}
    (h : ∀ᶠ n in (B.scale ι).f, ∃ L, Buckets id S B.F b (degrees P a n i) n.factorial tags L)
    (T : Subobject (B.obj P a q))
    (hT : ∀ j, let Band := band (B.jetScore P a q i)
      (Band S.keep ⊓ G) ⊓
      Band ((tags j).t • S.left) ⊓
      (Band ((tags j).u • S.right) ⊓ ledge B P a q ((↑(tags j).u:ℝ) • S.extra))
        ≤ T) :
    ledge B P a q S.full ⊓ (band (B.jetScore P a q i) S.need ⊓ G) ≤ T := by
  classical
  have s₀ : ∃ L : ℕ → J → Unary (P i),
      ∀ᶠ n in (B.scale ι).f, Buckets id S B.F b (degrees P a n i) n.factorial tags (L n) :=
    ⟨fun _ => Classical.epsilon _, h.mono fun _ h => Classical.epsilon_spec h⟩
  obtain ⟨L,sp⟩ := s₀
  apply le_of_in
  intro I a₀ ha
  rw [in_inf, in_inf,in_ledge hq full s.full.nonneg] at ha
  obtain ⟨⟨z,hz,rfl⟩,needz,gz⟩ := ha
  have hz' := hz.mono (sub_le_self _ s.full.nonneg)
  rw [in_band_iff hq need hz'] at needz
  let ret (j) := (↑(tags j).u:ℝ) • S.extra
  have rn (j) : 0 ≤ ret j := smul_nonneg (Rat.cast_nonneg.mpr (tags j).ul) s.extra.nonneg
  let w (j) := run (fun n => repeatOn P a i n (L n j)) z
  have wr j : BB (B.scale ι) B.F (q-ret j) (w j) := by
    rw [show q-ret j = S.net (tags j).u + (q-S.full) by unfold SplitSpec.net ret; abel]
    exact (repeatOn_bound (sp.mono fun _ v => v.tint j)).act hz (B.coords P a).slow
  have hw j := (wr j).mono (sub_le_self _ (rn j))
  have cut : ∀ᶠ r in pairs (B.scale ι) I,
      (∑ j, delta (w j) r) = delta z r ∧
      ∀ m j, let g := aisle i m (delta (w j) r)
        Realizes id r.n.factorial g ((tags j).t • S.left) ∧
        Realizes id r.n.factorial g ((tags j).u • S.right) ∧ Realizes id r.n.factorial g S.keep := by
    filter_upwards [needz,(pairs_tendsto _ _).eventually sp] with r needz bk
    have eq m j : aisle i m (delta (w j) r) = L r.n j (aisle i m (delta z r)) := by
      unfold w
      rw [delta_run,aisle_repeat _ _ _ (bk.piece (aisle_pure _ _) j).1]
    constructor
    · apply aisle_ext (i:=i)
      intro m
      rw [map_sum]
      simp_rw [eq]
      exact bk.sum (aisle_pure _ _) (needz m)
    · intro m j
      rw [eq]
      exact (bk.piece (aisle_pure _ _) j).2
  rw [read_via_sum hq hz' hw (cut.mono fun _ => And.left)]
  apply In.sum
  intro j _
  refine In.mono ?_ (hT j)
  rw [in_inf,in_inf,in_inf,in_inf]
  refine ⟨⟨⟨?_,hg I z _ hz' (hw j) gz⟩,?_⟩,?_,
    (in_ledge hq (extra.smul _) (rn j) _).mpr ⟨_,wr j,rfl⟩⟩
  · exact (in_band_iff hq keep (hw j)).mpr (cut.mono fun _ h m => (h.2 m j).2.2)
  · exact (in_band_iff hq (fun x hx => left x (Finsupp.support_smul hx)) (hw j)).mpr
      (cut.mono fun _ h m => (h.2 m j).1)
  · exact (in_band_iff hq (fun x hx => right x (Finsupp.support_smul hx)) (hw j)).mpr
      (cut.mono fun _ h m => (h.2 m j).2.1)

/-- Each bucket decomposition gives a convolution inequality with
slack. Thus a level inclusion even with no slack. -/
lemma Offers.part {S : SplitSpec (P i)} (h : Offers id (a i) S)
    (u : Factorial) (hq : q.IsPin)
    (g : Expr P) (stable : ∀ᶠ F in atTop,
      Stable i ((g.eval ((paint u F).mark P a q)).level 0)) :
    ∀ᶠ F in atTop,
      let v := (paint u F).mark P a q
      CanPart ((((toll S.full).inf (((target i S.need).shift (-↑(1:ℚ))).inf g)).eval v).level 0)
        ((((target i S.keep).shift (-↑(1:ℚ))).inf g).eval v)
        ((target i S.left).eval v)
        (((target i S.right).inf (credit S.extra)).eval v) := by
  have pt (D : Pattern (P i)) : ∀ᶠ F in atTop, ∀ x ∈ D.support, (P i).GoodPoint x F :=
    (eventually_all_finset _).mpr (fun x _ => (P i).eventually_goodPoint x)
  filter_upwards [h.cert,stable,eventual_valid hq,eventual_valid h.toOk.full.pin,
    eventual_valid h.extra.pin,pt S.left,pt S.right,pt S.need,pt S.keep] with
    F cert stable hq full extra left right need keep
  dsimp only
  rw [Term.eval,Score.level_inf,toll_canvas _ _ _ hq full h.toOk.full.nonneg,
    Term.eval,Score.level_inf,Term.eval,Score.level_shift,sub_neg_eq_add,zero_add,
    target_canvas _ _ _ _ h.need le_rfl,one_smul]
  intro K hK
  apply ge_of_tendsto (Score.tendsto_level_left _ _)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
  obtain ⟨ε,hε,he⟩ := exists_rat_btwn (sub_pos.mpr ht)
  obtain ⟨J,fin,tags,b,total,bk⟩ := cert ε (Rat.cast_pos.mp hε)
  apply literal h.toOk hq full extra stable left right need keep
    (bk.filter_mono u.toFilter_le)
  intro j
  dsimp only
  apply le_trans _ (Score.inf_le_level_add
    ((show t ≤ 1-ε by linarith).trans
      (by exact_mod_cast total j) : t ≤ ((tags j).t:ℝ) + (tags j).u))
  rw [Score.level_inf,Score.level_inf,target_canvas _ _ _ _ h.left (tags j).th]
  have gate {z : ℚ} (hz : z ≤ 1) :
      let B := paint u F
      let v := B.mark P a q
      band (B.jetScore P a q i) S.keep ⊓ (g.eval v).level 0 ≤
        ((((((target i S.keep).shift (-↑(1:ℚ))).inf g).eval v).scale K).shift 1).level z := by
    dsimp only
    rw [Score.level_shift, Score.level_scale _ hK]
    refine le_trans ?_ (Score.antitone _ (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast hz)) hK.le))
    rw [Term.eval,Score.level_inf,Term.eval,Score.level_shift,sub_neg_eq_add,zero_add,
      target_canvas _ _ _ _ h.keep le_rfl,one_smul]
  refine le_inf (inf_le_left.trans (inf_le_inf (gate (tags j).th) le_rfl))
    (le_inf (inf_le_left.trans (inf_le_left.trans (gate (tags j).uh))) ?_)
  rw [Term.eval,Score.level_inf,target_canvas _ _ _ _ h.right (tags j).uh,
    credit_canvas _ _ _ hq extra h.extra.nonneg (by exact_mod_cast (tags j).ul)
      (by exact_mod_cast (tags j).uh)]
  exact inf_le_right

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
