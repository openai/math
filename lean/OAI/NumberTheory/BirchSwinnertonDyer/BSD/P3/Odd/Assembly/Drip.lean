module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Fountain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank

/-!
# Approximate pulse

Insert into a y-column via retracts, then transfer back to x.
The amplified identity, short envelope error and the two retracts
give the rank bound for discrepancy on the prefix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Odd.Assembly
open P2 P4 P5 P5.Trial Log BSD.Bound
open Trip SharedCat

namespace Fountain

/-! ## Amplified calculation -/

namespace Law

section
variable {A : Type*} [Ring A] {S : Subring A} {D : Type*} [Category* D] [Abelian D]
  (F : Raw A ⥤ D) [F.Additive] (L : Len D ENNReal)

private lemma sum_le {X Y : Raw A} {I : Type} [Fintype I] (f : I → (X ⟶ Y)) {r : ENNReal}
    (h : ∀ i, L.rk (F.map (f i)) ≤ r) :
    L.rk (F.map (∑ i, f i)) ≤ Fintype.card I * r := by
  rw [F.map_sum]
  refine (L.rk_sum_le ..).trans ?_
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (by simp)

open Raw in
private lemma copies_le (m : BSD.Shape) {X Y : Raw A} (f : X ⟶ Y) {r : ENNReal}
    (h : L.rk (F.map f) ≤ r) :
    L.rk (F.map ((copies m).map f)) ≤ Fintype.card m * r := by
  have expand :
      (copies m).map f = ∑ i : m, sumProj (fun _ => X) i ≫ f ≫ sumIncl (fun _ => Y) i := by
    have eqi : 𝟙 ((copies m).obj X) = _ := (sum_total (fun _ : m => X)).symm
    calc
      _ = 𝟙 _ ≫ (copies m).map f := by simp
      _ = _ := by
        rw [eqi, Preadditive.sum_comp]
        apply Finset.sum_congr rfl
        intro i _
        exact (Category.assoc ..).trans (by rw [show (copies m).map f =
          sumMap (fun _ => f) from rfl, sumIncl_map])
  rw [expand]
  refine sum_le F L _ (fun i => ?_)
  rw [F.map_comp, F.map_comp]
  exact (L.rk_comp_le_right ..).trans ((L.rk_comp_le_left ..).trans h)

variable (m : BSD.Shape)
  {I : Type} [Fintype I] {X Y Y' Z Z' : RawOver S}

local notation "G" => amp S m

private lemma amp_le
    (f : I → (X ⟶ Y)) (g : I → (Y' ⟶ Z')) (h : I → (Y ⟶ Z))
    (t : Y' ⟶ Y) (s : X ⟶ Z) (c : Z' ⟶ Z)
    (j : (G).obj Y ⟶ (G).obj Y')
    (short : j ≫ (G).map t = 𝟙 _)
    (total : ∑ i, f i ≫ h i = s) {r : ENNReal}
    (loss : ∀ i, L.rk (F.map (g i ≫ c - t ≫ h i).raw) ≤ r) :
    L.rk (F.map ((∑ i, (G).map (f i) ≫ j ≫ (G).map (g i)) ≫ (G).map c - (G).map s))
      ≤ Fintype.card I * (Fintype.card m * r) := by
  rw [Preadditive.sum_comp, ← total, Functor.map_sum, ← Finset.sum_sub_distrib]
  refine sum_le F L _ (fun i => ?_)
  have eqn :
      ((G).map (f i) ≫ j ≫ (G).map (g i)) ≫ (G).map c - (G).map (f i ≫ h i) =
        (G).map (f i) ≫ j ≫ (G).map (g i ≫ c - t ≫ h i) := by
    simp only [Functor.map_sub, Functor.map_comp, Preadditive.comp_sub, Category.assoc]
    rw [← Category.assoc j ((G).map t), short, Category.id_comp]
  rw [eqn, F.map_comp, F.map_comp]
  exact (L.rk_comp_le_right ..).trans ((L.rk_comp_le_right ..).trans
    (copies_le F L m _ (loss i)))

local notation "M" => Raw.copies m

private lemma law_le {U V : Subring A} (a : U ≤ S) (b : V ≤ S)
    {x z z' : RawOver U} {y y' : RawOver V}
    (f : I → ((RawOver.enlarge a).obj x ⟶ (RawOver.enlarge b).obj y))
    (g : I → ((RawOver.enlarge b).obj y' ⟶ (RawOver.enlarge a).obj z'))
    (h : I → ((RawOver.enlarge b).obj y ⟶ (RawOver.enlarge a).obj z))
    (t : y' ⟶ y) (s : x ⟶ z) (c : z' ⟶ z)
    (j : (M).obj y.raw ⟶ (M).obj y'.raw)
    (short : j ≫ (M).map t.raw = 𝟙 _)
    (total : ∑ i, f i ≫ h i = (RawOver.enlarge a).map s) {r : ENNReal}
    (loss : ∀ i, L.rk (F.map
      (g i ≫ (RawOver.enlarge a).map c - (RawOver.enlarge b).map t ≫ h i).raw) ≤ r) :
    L.rk (F.map ((∑ i, ((M).map (f i).raw : (M).obj x.raw ⟶ (M).obj y.raw) ≫
      j ≫ ((M).map (g i).raw : (M).obj y'.raw ⟶ (M).obj z'.raw)) ≫
      (M).map c.raw - (M).map s.raw)) ≤ Fintype.card I * (Fintype.card m * r) :=
  amp_le F L m f g h ((RawOver.enlarge b).map t) ((RawOver.enlarge a).map s)
    ((RawOver.enlarge a).map c) j short total loss

omit [F.Additive] in
private lemma whisker (f : X ⟶ Y) (g : Y ⟶ Y') (h : Y' ⟶ Z) :
    L.rk (F.map (f ≫ g ≫ h).raw) ≤ L.rk (F.map g.raw) := by
  change L.rk (F.map (f.raw ≫ g.raw ≫ h.raw)) ≤ _
  rw [F.map_comp, F.map_comp]
  exact (L.rk_comp_le_right ..).trans (L.rk_comp_le_left ..)

private lemma lands_sum {x y y' z : Raw A}
    (f : I → (x ⟶ y)) (j : y ⟶ y') (g : I → (y' ⟶ z))
    {B : Subobject (F.obj y')} {C : Subobject (F.obj z)}
    (land : Subobject.push (F.map j) ⊤ ≤ B)
    (back : ∀ i, B.push (F.map (g i)) ≤ C) :
    Subobject.push (F.map (∑ i, f i ≫ j ≫ g i)) ⊤ ≤ C := by
  rw [F.map_sum, Subobject.push_le_iff, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero (fun i _ => Subobject.push_le_iff.mp ?_)
  rw [F.map_comp, Subobject.push_comp, F.map_comp, Subobject.push_comp]
  exact (Subobject.push_mono _ ((Subobject.push_mono _ le_top).trans land)).trans (back i)

private lemma over_sum {x y : Raw A} (f : I → (x ⟶ y)) (h : ∀ i, (f i).over S) :
    (∑ i, f i).over S := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact Proj.Hom.over.zero
  | @insert i s hh ih => rw [Finset.sum_insert hh]; exact (h i).add ih

end

end Law

/-! ## The preliminary extension -/

variable {R : Realization} [R.World] {T : Primary} {q : Pulse} {v ε : ℝ}
  (k : Fountain R T q v ε)

abbrev Index (R : Realization) (q : Pulse) :=
  Fin ⌈R.b/q.d⌉₊ × Fin ⌈q.t/R.b⌉₊

abbrev xsplit :
    Factor (R.arch q.x q.p (q.p+q.t)) (q.L₁ R) ⌈q.t/R.b⌉₊ :=
  factorArch R _ _ k.pos

abbrev ysplit :
    Factor (q.R₁ R) (R.arch q.y 0 q.d) ⌈R.b/q.d⌉₊ :=
  factorOne R _ k.proper.d_pos

local notation "xcrop" => crop R q.x (q.p-q.t) q.z (q.p-q.t) (q.p+q.t)
local notation "xtail" => crop R q.x q.p (q.p+q.t) (q.p-q.t) (q.p+q.t)
local notation "ycrop" => crop R q.y 0 q.u 0 q.d

abbrev f (i : Index R q) :=
  outbound R q.toCouple (𝟙 _) (k.ysplit.out i.1) (k.xsplit.out i.2)

abbrev g (i : Index R q) :=
  inbound R q.toCouple k.post.g (k.xsplit.inn i.2) (k.ysplit.inn i.1)

abbrev h (i : Index R q) :=
  inbound R q.toCouple ((q.K R).map xtail (𝟙 _)) (k.xsplit.inn i.2) (k.ysplit.inn i.1)

abbrev af (i : Index R q) :
    R.archL q.x T.obj.ι q.p (q.p+q.t) ⟶ R.archL q.y T.obj.ι 0 q.d :=
  (Raw.copies T.obj.ι).map (k.f i).raw

abbrev ag (i : Index R q) :
    R.archL q.y T.obj.ι 0 q.u ⟶ R.archL q.x T.obj.ι (q.p-q.t) q.z :=
  (Raw.copies T.obj.ι).map (k.g i).raw

def drip := ∑ i, k.af i ≫ k.spring ≫ k.ag i

lemma drip_over : k.drip.over (q.pair R) := by
  refine Law.over_sum _ (fun i => Proj.Hom.over.comp ?_ (k.over.comp ?_))
  · exact Raw.sumMap_over fun _ => (k.f i).raw_over
  · exact Raw.sumMap_over fun _ => (k.g i).raw_over

lemma drip_lands (p : Nat.Primes) (n : ℕ) (test : (p,n) ∈ R.trialObs.tests v) :
    Subobject.push ((R.eye p n).map k.drip) ⊤ ≤ R.sheet q.x T q.b q.a (q.p-q.t) q.z p n :=
  Law.lands_sum _ k.af k.spring k.ag (k.lands p n test)
    (fun i => k.post.back (k.xsplit.inn i.2) (k.ysplit.inn i.1) p n)

private lemma total : ∑ i, k.f i ≫ k.h i = (leftF R q.toCouple).map xtail := by
  rw [Fintype.sum_prod_type]
  exact round_simple R q.toCouple xtail k.xsplit k.ysplit

private lemma loss (p : Nat.Primes) (n : ℕ) (i : Index R q) :
    (R.eyeLen p n).rk ((R.eye p n).map (k.g i ≫ (leftF R q.toCouple).map xcrop -
      (rightF R q.toCouple).map ycrop ≫ k.h i).raw)
      ≤ ENNReal.ofReal ((q.L - q.S.mu) * q.d / R.b^2) := by
  rw [g, h, inbound_post, ← inbound_K, ← inbound_sub]
  exact (Law.whisker ..).trans (k.post.error p n)

def err :=
  k.drip ≫ R.cropL q.x T.obj.ι (q.p-q.t) q.z (q.p-q.t) (q.p+q.t) -
    R.cropL q.x T.obj.ι q.p (q.p+q.t) (q.p-q.t) (q.p+q.t)

private lemma total_loss (p : Nat.Primes) (n : ℕ) :
    (R.eyeLen p n).rk ((R.eye p n).map k.err) ≤ Fintype.card (Index R q) *
      (Fintype.card T.obj.ι * ENNReal.ofReal ((q.L - q.S.mu) * q.d / R.b^2)) :=
  Law.law_le (R.eye p n) (R.eyeLen p n) T.obj.ι (q.cross R).left (q.cross R).right
    k.f k.g k.h ycrop xtail xcrop k.spring k.short k.total (k.loss p n)

lemma drip_error (p : Nat.Primes) (n : ℕ) :
    erk ((R.eye p n).map k.err) ≤ ENNReal.ofReal (Realization.eyeUnit p n * ε) := by
  have hp := Realization.eyeUnit_pos p n
  rw [ENNReal.ofReal_mul hp.le, mul_comm, ← ENNReal.div_le_iff
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  refine (k.total_loss p n).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal k.bound)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp [Index, mul_assoc]

end Fountain

/-! ## Price -/

variable {I J : Type}

-- As in GoodOver.sum
open Plot in
private lemma Cheap.sum {A : Type*} [Ring A] {X Y : I → Raw A} {L : Plot A}
    {b : Budget I} {n : I → Type} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)] (hn : b.Fits (fun i => Log.Shape.of (n i)))
    (F : ∀ i, n i → (X i ⟶ Y i))
    (hX : b.Fits (fun i => (X i).shape)) (hY : b.Fits (fun i => (Y i).shape))
    (hF : Cheap L (b.comp Sigma.fst) (fun ij : (Σ i, n i) => F ij.1 ij.2)) :
    Cheap L b (fun i => ∑ j, F i j) := by
  apply Good.test hY hX
  intro J r u v
  refine (Tame.sum (hn.comp r)
      (fun j k => (F (r j) k).matrix (u j) (v j)) ?_).congr ?_
  · exact Good.entry_reindex hF (fun jk : (Σ j, n (r j)) => ⟨r jk.1, jk.2⟩) .rfl
      (fun jk => u jk.1) (fun jk => v jk.1)
  · intro j
    let entry : (X (r j) ⟶ Y (r j)) →+ A := {
      toFun := fun x => x.matrix (u j) (v j)
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
    exact (map_sum entry _ _).symm

namespace Fountain

variable {R : Realization} [R.World] {T : Primary} {u : I → ℝ}

private lemma ceil {r : I → ℝ} (h : ExpLin u r) : ExpLin u (fun i => ⌈r i⌉₊) := by
  refine (h.abs.add (.const u 1)).of_le' (fun i => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans
    (Nat.ceil_lt_add_one (abs_nonneg _)).le

private lemma cheap_arch (x : I → ℝ) {p z : I → ℝ} (hp : ExpLin u p) (hz : ExpLin u z) :
    R.plot.GoodOver (.quick u) (fun i => 𝟙 (R.arch (x i) (p i) (z i))) :=
  R.good_arch x (Budget.quick_sm.mpr ((hz.sub hp).max (ExpLin.const _ 0)))

private lemma fits_arch (x : I → ℝ) {p z : I → ℝ} (hp : ExpLin u p) (hz : ExpLin u z) :
    (Budget.quick u).Fits (fun i => (R.archL (x i) T.obj.ι (p i) (z i)).shape) :=
  (R.good_archL x (Budget.room _ _)
    (Budget.quick_sm.mpr ((hz.sub hp).max (ExpLin.const _ 0)))).row

omit [R.World] in
private lemma copies_cheap (m : BSD.Shape) {b : Budget I} {S : I → Subring R.A}
    {X Y : ∀ i, RawOver (S i)} {f : ∀ i, X i ⟶ Y i}
    (h : R.plot.GoodOver b f) :
    Cheap R.plot b (fun i => (Raw.copies m).map (f i).raw) :=
  Plot.good_copies (b.room m) (fun i => (f i).raw) h

variable {q : I → Pulse} {v ε : I → ℝ} {k : ∀ i, Fountain R T (q i) (v i) (ε i)}

private lemma cheap_terms (flow : Flows R T u k) (r : J → I)
    (i : ∀ j, Index R (q (r j))) :
    Cheap R.plot (.quick (u ∘ r)) (fun j =>
      (k (r j)).af (i j) ≫ (k (r j)).spring ≫ (k (r j)).ag (i j)) := by
  let x j := (q (r j)).x
  let y j := (q (r j)).y
  let z j := (q (r j)).toCouple
  let p j := (q (r j)).p
  have hp : ExpLin (u ∘ r) p := flow.moves.p.comp r
  have ht : ExpLin (u ∘ r) (fun j => (q (r j)).t) := flow.moves.t.comp r
  have fx := good_factorArch R x p (fun j => (k (r j)).pos)
    (Budget.quick_sm.mpr ht) (fun j => (i j).2)
  have fy := good_factorOne R y (fun j => (k (r j)).proper.d_pos)
    (Budget.quick_sm.mpr (flow.moves.d.comp r)) (fun j => (i j).1)
  refine Cheap.chain ?_ ((flow.spring.pull r).chain ?_)
  · have hx := cheap_arch (R := R) x hp (hp.add ht)
    have hy := cheap_arch (R := R) y (.const _ 0) (flow.moves.d.comp r)
    exact copies_cheap _ (good_outbound R z hx hy
      ((good_kn R z hx hy).congr (fun _ => Kronecker.map_id _)) fy.1 fx.1)
  · exact copies_cheap _ (good_inbound R z
      (cheap_arch y (.const _ 0) (flow.moves.u.comp r))
      (cheap_arch x (hp.sub ht) (flow.moves.z.comp r))
      (flow.g.pull r) fx.2 fy.2)

lemma Flows.drip (flow : Flows R T u k) :
    Cheap R.plot (.quick u) (fun i => (k i).drip) := by
  have hp : ExpLin u (fun i => (q i).p) := flow.moves.p
  have ht : ExpLin u (fun i => (q i).t) := flow.moves.t
  refine Cheap.sum (n := fun i => Index R (q i)) ?_
    (fun i j => (k i).af j ≫ (k i).spring ≫ (k i).ag j)
    (fits_arch _ hp (hp.add ht)) (fits_arch _ (hp.sub ht) flow.moves.z)
    (cheap_terms flow (Sigma.fst : (Σ i, Index R (q i)) → I) Sigma.snd)
  apply Budget.quick_sm.mpr
  change ExpLin u (fun i => Fintype.card (Index R (q i)))
  simp only [Index, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, div_eq_mul_inv]
  exact (ceil ((ExpLin.const _ R.b).mul flow.inv)).mul (ceil (ht.mul (.const _ _)))

end Fountain
end BSD.P3.Odd.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
