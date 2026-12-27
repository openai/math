module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Radius
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Trace

/-!
# Translating probe approximants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive Opposite SharedCat
open Adic Filter _root_.CochainComplex CochainComplex
open Local Subobject

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasLimitsOfShape ℕᵒᵖ C]

variable {p : Nat.Primes} {W B D : C} {T : Type*} [AddCommGroup T]

/-- Differential estimate (from edges) spelling out the two controls.

`bound` tests correction of u₀ by a column in the 0 cutoff (through tau).
Whenever hit, the approximation is good through a given depth. -/
structure Spray (D₁ : Slot p D) (U : Slot p B)
    (r : Radius p) (d : B ⟶ D)
    (u₀ : W ⟶ D) (col : T →+ (W ⟶ B)) (tau : T → T)
    (z : ℕ → T →+ T) (hit : ℕ → ℕ → T → Prop) : Prop where
  bound (P : ℕ) (y : T) : ∃ t : ℝ, (D₁.U r.cut t).Factors
    ((p : ℕ)^P • u₀ + col (tau y) ≫ d)
  deep (t : ℝ) : ∃ N : ℕ, ∀ (P : ℕ) (x : T), hit N P x →
    ∃ s : ℝ, (D₁.U s t).Factors ((p : ℕ)^P • u₀ + col x ≫ d)
  slot : ∃ t : ℝ, ∀ x, (U.U r.cut t).Factors (col x)
  shift (n x) : col (z n x) = col x ≫ U.x n
  low : ∃ t : ℝ, ∀ x, (U.U 0 t).Factors (col (tau x))

variable {r : Radius p} {U : Slot p B} {D₁ : Slot p D}

/-- Numerators of partial sums on the low disk: denominators p^m. -/
def LowTail (r : Radius p) (U : Slot p B) (l : ℕ → (W ⟶ B)) : Prop :=
  l 0 = 0 ∧ ∀ m, ∃ a, MapsTo a ⊤ (U.U 0 0) ∧
    l (m+1) = p.val • (l m + a ≫ U.x (r.k*m))

/-- Integral data coming from the spray and a trace decomposition. -/
structure Shower (D₁ : Slot p D) (U : Slot p B) (r : Radius p) (d : B ⟶ D)
    (u : W ⟶ D) (v : W ⟶ B) (l : ℕ → (W ⟶ B)) : Prop where
  bound : ∃ t, MapsTo u ⊤ (D₁.U r.cut t)
  compact : MapsTo v ⊤ (U.U r.cut 0)
  stream : LowTail r U l
  deep (t : ℝ) : ∀ᶠ m in atTop, ∃ c,
    MapsTo (p.val^m • u - (p.val^m • v + l m) ≫ d) ⊤ (D₁.U c t)

/-- A puncture representative, and a bounded column passing a
prescribed test. Adding partial sums makes this column an approximate
primitive to arbitrary depth. -/
def Pitch (H : CochainComplex C ℤ) (U : ∀ i, Slot p (H.X i)) (r : Radius p)
    (test : ℕ → (W ⟶ H.X 1) → Prop) (c : W ⟶ (down.obj H).homology 1) : Prop :=
  ∃ n u v l, (down.obj H).IsRep (𝟭 C) 1 u (p.val^n • c) ∧ test n v ∧
    Shower (U 2) (U 1) r (H.d 1 2) u v l

omit [HasLimitsOfShape ℕᵒᵖ C] in
lemma spray_factor {S : Subobject B} {x : W ⟶ B} :
    MapsTo x ⊤ S ↔ S.Factors x := by rw [MapsTo, push_top, image_le_iff]

variable {H : CochainComplex C ℤ} {A : ∀ i, Slot p (H.X i)}
variable {u₀ : W ⟶ H.X 2} {col : T →+ (W ⟶ H.X 1)}
variable {tau : T → T} {z : ℕ → T →+ T} {hit : ℕ → ℕ → T → Prop}
variable {jet : ℕ → T → Prop}

variable {test : ℕ → (W ⟶ H.X 1) → Prop} {c : W ⟶ (down.obj H).homology 1}

lemma Spray.pitch
    (spr : Spray (A 2) (A 1) r (H.d 1 2) u₀ col tau z hit)
    (tr : Trace p z r.k tau hit jet)
    (hs : ∀ n x, jet n x → test n (col x))
    (hu₀ : ∀ (n : ℕ) y, (down.obj H).IsRep (𝟭 C) 1
      (p.val^n • u₀ + col (tau y) ≫ H.d 1 2) (p.val^n • c)) :
    Pitch H A r test c := by
  obtain ⟨s, sb⟩ := spr.slot
  obtain ⟨t, tb⟩ := spr.low
  obtain ⟨h, hh⟩ := exists_nat_gt ((-min s t) * p.val)
  have hh' : -min s t ≤ h / (p.val : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast p.prop.pos)).mpr hh.le
  have launch c {r : ℝ} (hr : min s t ≤ r) x (hx : ((A 1).U c r).Factors (col x)) :
      MapsTo (col (z h x)) ⊤ ((A 1).U c 0) := by
    rw [spr.shift]
    exact (spray_factor.mpr hx).comp
      (((A 1).push_x_le ..).trans ((A 1).anti _ (by linarith)))
  obtain ⟨n, y, b, v, hb, zero, step, hits⟩ := tr h
  obtain ⟨r', bd⟩ := spr.bound n y
  refine ⟨n, _, _, fun m => col (z h (v m)), hu₀ n y, hs _ _ hb, ⟨_, spray_factor.mpr bd⟩,
    launch _ (min_le_left ..) _ (sb b), ?_, ?_⟩
  · refine ⟨by simp only [zero, map_zero], fun m => ?_⟩
    obtain ⟨a, ha⟩ := step m
    refine ⟨_, launch _ (min_le_right ..) _ (tb a), ?_⟩
    dsimp only
    rw [ha, map_nsmul, map_nsmul, map_add, map_add, spr.shift h (z _ _),
      spr.shift _ (tau a), spr.shift h (tau a), assoc, assoc,
      ← (A 1).x_add, ← (A 1).x_add, add_comm h]
  · intro t
    obtain ⟨N, hN⟩ := spr.deep t
    filter_upwards [eventually_ge_atTop N] with m hm
    obtain ⟨s, e⟩ := hN _ _ (hits N m hm)
    rw [add_comm n, pow_add, mul_smul, map_sub, map_add, map_nsmul,
      map_nsmul, sub_comp, ← add_sub_assoc, nsmul_comp, ← smul_add] at e
    exact ⟨s, spray_factor.mpr e⟩

namespace Shower

omit [HasLimitsOfShape ℕᵒᵖ C] in
lemma rescue {n : ℕ} {f : W ⟶ B} {X : Subobject B}
    (tf : TF n X.quot) (h : MapsTo (n • f) ⊤ X) :
    MapsTo f ⊤ X := by
  rw [mapsTo_iff_zero, nsmul_comp, comp_nsmul] at h
  rw [mapsTo_iff_zero]
  apply tf.cancel
  rwa [smul_zero]

variable {S : C}

lemma reflect_leg (A : Slot p S) (f : W ⟶ S) (n : ℕ)
    (s t : ℝ) (lo : MapsTo f ⊤ (A.U (grid p n) s))
    (hi : MapsTo (f ≫ (A.x ((p:ℕ)^(n+1)) - (p:ℕ) • 𝟙 _)) ⊤ (A.U (grid p n) t)) :
    MapsTo f ⊤ (A.U (grid p n) t) := by
  let k := (p:ℕ)^(n+1)
  have step : 1 ≤ (k:ℝ) / (p:ℕ) := by
    rw [one_le_div (by exact_mod_cast p.2.pos)]
    exact_mod_cast Nat.le_self_pow (by omega : n+1≠0) (p:ℕ)
  obtain ⟨m, hm⟩ := exists_nat_gt (t-s)
  have bound (i : ℕ) : MapsTo f ⊤ (A.U (grid p n) (min (s+i) t)) := by
    induction i with
    | zero => exact lo.mono_right (A.anti _ (by simp))
    | succ i ih =>
      apply rescue (A.quot_tf ..)
      have le : min (s+(i+1:ℕ)) t ≤ min (s+i) t + (k:ℝ)/(p:ℕ) := by
        push_cast
        rcases le_total (s+i) t with h | h
        · rw [min_eq_left h]; exact (min_le_left ..).trans (by linarith)
        · rw [min_eq_right h]; exact (min_le_right ..).trans (by linarith)
      simpa [k] using (ih.comp (g := A.x k)
        ((A.push_x_le ..).trans (A.anti _ le))).sub
        (hi.mono_right (A.anti _ (min_le_right ..)))
  simpa [min_eq_right (by linarith : t ≤ s + m)] using bound m

/-- Cutoff enlargement reflects depth. -/
lemma reflect_step (A : Slot p S) (f : W ⟶ S) (n : ℕ)
    (s t : ℝ) (lo : MapsTo f ⊤ (A.U (grid p n) s))
    (hi : MapsTo f ⊤ (A.U (grid p (n+1)) t)) :
    MapsTo f ⊤ (A.U (grid p n) t) := by
  let d := A.x ((p:ℕ)^(n+1)) - (p:ℕ) • 𝟙 _
  have hd : Subobject.MapsTo d (A.U (grid p n) s) (A.U (grid p n) s) :=
    (A.maps_x ..).sub ((Subobject.MapsTo.id _).nsmul _)
  suffices ∀ m, MapsTo (f ≫ (iter d m)) ⊤ (A.U (grid p n) t) →
      MapsTo f ⊤ (A.U (grid p n) t) from this _ (hi.comp (A.step n t))
  intro m h
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [iter_succ, ← assoc] at h
    exact ih (reflect_leg A _ _ _ _ (lo.comp (hd.iter m)) h)

lemma reflect (A : Slot p S) (f : W ⟶ S) (n : ℕ)
    {s t c : ℝ} (lo : MapsTo f ⊤ (A.U (grid p n) s))
    (hi : MapsTo f ⊤ (A.U c t)) :
    MapsTo f ⊤ (A.U (grid p n) t) := by
  have h (m : ℕ) (hi : MapsTo f ⊤ (A.U (grid p (n+m)) t)) : MapsTo f ⊤ (A.U (grid p n) t) := by
    induction m with
    | zero => exact hi
    | succ m ih =>
      exact ih (reflect_step A f _ _ _
        (lo.mono_right (A.mono ((grid_strictMono p).monotone (Nat.le_add_right ..)) _)) hi)
  obtain ⟨m, hm⟩ := grid_cofinal p c
  exact h m (hi.mono_right
    (A.mono (hm.trans ((grid_strictMono p).monotone (Nat.le_add_left ..))) _))

end Shower

variable {l : ℕ → (W ⟶ B)}

lemma LowTail.low (h : LowTail r U l) (m : ℕ) :
    MapsTo (l m) ⊤ (U.U 0 0) := by
  induction m with
  | zero => rw [h.1]; exact MapsTo.zero ..
  | succ m ih =>
    obtain ⟨a, ha, e⟩ := h.2 m
    rw [e]
    exact (ih.add (ha.comp (U.maps_x ..))).nsmul _

namespace Shower

variable {u : W ⟶ D} {v : W ⟶ B} {d : B ⟶ D}
  (s : Shower D₁ U r d u v l)
include s

lemma stage (m : ℕ) : MapsTo (p.val^m • v + l m) ⊤ (U.U r.cut 0) :=
  (s.compact.nsmul _).add ((s.stream.low m).mono_right (U.mono (r.high_nonneg 0) _))

variable {j : ℕ} (shift : MapsTo d (U.U r.cut 0) (D₁.U (r.high j) 0))
include shift

lemma lands : MapsTo u ⊤ (D₁.U r.cut 0) := by
  obtain ⟨t, ht⟩ := s.bound
  obtain ⟨m, c, hc⟩ := (s.deep 0).exists
  have e := (hc.mono_right (D₁.mono (le_max_left _ (r.high j)) _)).add
    (((s.stage m).comp shift).mono_right (D₁.mono (le_max_right ..) _))
  rw [sub_add_cancel] at e
  exact reflect D₁ u r.q ht (rescue ((D₁.quot_tf ..).pow m) e)

/-- Arbitrarily deep precision at fixed cutoff. -/
lemma deeper (t : ℝ) : ∀ᶠ m in atTop,
    MapsTo (p.val^m • u - (p.val^m • v + l m) ≫ d) ⊤ (D₁.U (r.high j) t) := by
  have h := (s.lands shift).mono_right (D₁.mono (r.high_mono (Nat.zero_le j)) _)
  exact (s.deep t).mono fun m ⟨_, hc⟩ =>
    reflect D₁ _ _ ((h.nsmul _).sub ((s.stage m).comp shift)) hc

end Shower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling
