module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RMat.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RapidSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

variable [CostLinear ℝ C]

namespace Decays

lemma mulEither {I : Type*} {u p q : I → ℝ} {a b : ℝ}
    {f g k : I → End (Formal.of W)}
    (hf : Decays u a p f) (hg : Decays u b q g)
    (h : ∀ i, k i = 0 ∨ k i = f i * g i ∨ k i = g i * f i) :
    Decays u (a + b) (fun i => p i + q i) k := by
  classical
  have h' := ((hg.mul hf).relax (add_comm a b).le).of_le (g' := fun i => p i + q i)
    (fun _ => (add_comm ..).le)
  refine (ite (fun i => k i = 0) zero
    (ite (fun i => k i = f i * g i) (hf.mul hg) h')).congr fun i => ?_
  split_ifs with hi hi'
  · exact hi.symm
  · exact hi'.symm
  · exact (((h i).resolve_left hi).resolve_left hi').symm

end Decays

namespace RMat

variable {X Y Z U : RList}

/-- Inner summation, allowing masks and the opposite order. -/
lemma Decay.inner {I : Type*} {u r : I → ℝ} (o : I → Z) (n : I → X)
    {a b : ℝ} {p : Z → Y → ℝ} {q : Y → X → ℝ}
    {f : RMat W Y Z} {g : RMat W X Y} {k : I → Y → End (Formal.of W)}
    (hf : Decay a p f) (hg : Decay b q g)
    (ho : Moderate u (fun i => Z.r (o i)))
    (hn : Moderate u (fun i => X.r (n i)))
    (hp : ∀ i j, Y.r j - (Z.r i : ℝ) ≤ p i j)
    (hk : ∀ i j, k i j = 0 ∨ k i j = f (o i) j * g j (n i) ∨ k i j = g j (n i) * f (o i) j)
    (hr : ∀ i j, k i j ≠ 0 → r i ≤ max (p (o i) j) 0 + max (q j (n i)) 0) :
    (∀ i, Summable (k i)) ∧ Decays u (a + b) r (fun i => ∑' j, k i j) := by
  let I' := Σ _ : I, Y
  let G := Y.grading u
  have h1 := (hf.atIndex (I := I') (fun x => o x.1) Sigma.snd).gain_nonneg.mono (v := G.param)
    (ho.ell.comp Sigma.fst |>.mono G.poly_base |>.add G.moderate_deg.ell)
  have h2 := (hg.atIndex (I := I') Sigma.snd (fun x => n x.1)).gain_nonneg.mono (v := G.param)
    (G.moderate_deg.ell.add ((hn.ell.comp Sigma.fst).mono G.poly_base))
  have h3 := h1.mulEither h2 (fun x => hk x.1 x.2)
  let cost (x : I') := max (p (o x.1) x.2) 0
  have pays : Decays.Pays G cost := by
    refine ⟨fun _ => le_max_right .., ?_⟩
    refine Moderate.of_le' (f := fun x => cost x + Z.r (o x.1)) ?_ ?_
    · growth_bound
    · intro x
      rw [Nat.abs_cast]
      exact sub_le_iff_le_add.mp ((hp ..).trans (le_max_left ..))
  exact Decays.grade pays
    (h3.of_le fun _ => le_add_of_nonneg_right (le_max_right ..))
    (h3.of_le_nz fun _ => hr _ _)

lemma mod_o (X Y : RList) : Moderate (size X Y) (fun i => Y.r i.1) := by
  unfold size; growth_bound

lemma mod_n (X Y : RList) : Moderate (size X Y) (fun i => X.r i.2) := by
  unfold size; growth_bound

lemma pay_band (i : Y) (j : X) : X.r j - (Y.r i : ℝ) ≤ band X Y i j := by
  rw [band_symm]
  exact le_abs_self _

section

variable {a b : ℝ} {p : Z → Y → ℝ} {q : Y → X → ℝ} {r : Z → X → ℝ}
  {f : RMat W Y Z} {g : RMat W X Y}

lemma Decay.summable (hf : Decay a p f) (hg : Decay b q g)
    (hp : ∀ i j, Y.r j - (Z.r i : ℝ) ≤ p i j)
    (i : Z) (k : X) : Summable (fun j => f i j * g j k) :=
  (hf.inner (r := fun _ => 0) Prod.fst Prod.snd hg (mod_o ..) (mod_n ..) hp
    (fun _ _ => .inr (.inl rfl))
    (fun _ _ _ => add_nonneg (le_max_right ..) (le_max_right ..))).1 (i, k)

lemma Decay.mul_of_paid (hf : Decay a p f) (hg : Decay b q g)
    (hp : ∀ i j, Y.r j - (Z.r i : ℝ) ≤ p i j)
    (hr : ∀ i j k, r i k ≤ p i j + q j k) :
    Decay (a + b) r (f * g) :=
  (hf.inner (r := fun i : Z × X => r i.1 i.2) Prod.fst Prod.snd hg (mod_o ..) (mod_n ..) hp
    (fun _ _ => .inr (.inl rfl))
    (fun _ j _ => (hr _ j _).trans (add_le_add (le_max_left ..) (le_max_left ..)))).2

lemma Decay.summable_rev (hf : Decay a p f) (hg : Decay b q g)
    (hp : ∀ i j, Y.r j - (Z.r i : ℝ) ≤ p i j)
    (i : Z) (k : X) : Summable (fun j => g j k * f i j) :=
  (hf.inner (r := fun _ => 0) Prod.fst Prod.snd hg (mod_o ..) (mod_n ..) hp
    (fun _ _ => .inr (.inr rfl))
    (fun _ _ _ => add_nonneg (le_max_right ..) (le_max_right ..))).1 (i, k)

lemma Decay.mul_rev_of_paid (hf : Decay a p f) (hg : Decay b q g)
    (hp : ∀ i j, Y.r j - (Z.r i : ℝ) ≤ p i j)
    (hr : ∀ i j k, r i k ≤ p i j + q j k) :
    Decay (a + b) r (g.t * f.t).t :=
  (hf.inner (r := fun i : Z × X => r i.1 i.2) Prod.fst Prod.snd hg (mod_o ..) (mod_n ..) hp
    (fun _ _ => .inr (.inr rfl))
    (fun _ j _ => (hr _ j _).trans (add_le_add (le_max_left ..) (le_max_left ..)))).2

end

lemma summable_entries {a : ℝ} {f : Y × X → End (Formal.of W)}
    (hf : Decays (size X Y) a (fun p => gain X Y p.1 p.2) f) :
    Summable f := by
  let G := (Y.grading (fun _ : Unit => 0)).prod (X.grading _)
  apply Decays.summable (f := fun _ => f) (a := a) (Decays.pays_deg G) _ ()
  refine ((hf.reindex (fun x : Σ _ : Unit, Y × X => x.2)).mono ?_).of_le ?_
  · have h : Moderate G.param (fun x => (Y.r x.2.1 : ℝ) + X.r x.2.2) := by
      exact G.moderate_deg.congr fun x => Nat.cast_add (Y.r x.2.1) (X.r x.2.2)
    unfold size
    exact (h.of_le' (by simp)).ell.add (h.of_le' (by simp)).ell
  · intro x
    exact (Nat.cast_add (R := ℝ) (Y.r x.2.1) (X.r x.2.2)).le

namespace Regular

omit [CostLinear ℝ C] in
lemma atRow {f : RMat W Y Z} (hf : Regular f) (i : Z) (X : RList) :
    Decays (size X Y) 0 (fun p => Y.r p.1) (fun p => f i p.1) :=
  ((hf.decay.atIndex (fun _ => i) Prod.fst).mono
    ((Poly.const _ (ell (Z.r i))).add (mod_o X Y).ell)).of_le_add
      (Poly.const _ (Z.r i)) fun _ => sub_le_iff_le_add.mp (pay_band ..)

omit [CostLinear ℝ C] in
lemma atCol {h : RMat W Z X} (hh : Regular h) (l : Z) (Y : RList) :
    Decays (size X Y) 0 (fun p => X.r p.2) (fun p => h p.2 l) :=
  ((hh.t.decay.atIndex (fun _ => l) Prod.snd).mono
    ((Poly.const _ (ell (Z.r l))).add (mod_n X Y).ell)).of_le_add
      (Poly.const _ (Z.r l)) fun _ => sub_le_iff_le_add.mp (pay_band ..)

variable {f : RMat W Z U} {g : RMat W Y Z} {h : RMat W X Y}

omit [CostLinear ℝ C] in
lemma base (hg : Regular g) :
    Decays (size Y Z) 0 (fun _ => 0) (fun p => g p.1 p.2) :=
  Decays.gain_zero hg

lemma summable3_path (hf : Regular f) (hg : Regular g) (hh : Regular h)
    (i : U) (l : X) :
    Summable (fun p : Z × Y => f i p.1 * g p.1 p.2 * h p.2 l) :=
  summable_entries ((((hf.atRow i Y).mul hg.base).mul (hh.atCol l Z)).of_le (by simp [gain]))

lemma summable3_cross (hf : Regular f) (hg : Regular g) (hh : Regular h)
    (i : U) (l : X) :
    Summable (fun p : Z × Y => f i p.1 * (h p.2 l * g p.1 p.2)) :=
  summable_entries (((hf.atRow i Y).mul ((hh.atCol l Z).mul hg.base)).of_le (by simp [gain]))

lemma summable3_cross' (hf : Regular f) (hg : Regular g) (hh : Regular h)
    (i : U) (l : X) :
    Summable (fun p : Z × Y => g p.1 p.2 * f i p.1 * h p.2 l) :=
  summable_entries (((hg.base.mul (hf.atRow i Y)).mul (hh.atCol l Z)).of_le (by simp [gain]))

end Regular

end RMat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
