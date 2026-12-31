module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Skinny

/-!
# Vertex records from tickets

Package all admissible simultaneous vertex lifts as a module.
These are projected later to Gazette wires.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Filter Studio Scale Fabric
open scoped Classical Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {I : Batch}
variable {R : Type} [Ring R] {F X : Fabric R (HD I K)} {p : Panel K}
  {S : Finset (Place ℚ)} {J : Finset ℕ} {z x : ℕ} {k : Set (HD I K)}
  {t : Roll F MonoT} {t' : Roll X MonoT}
  {B : Type} {sp : F.Spin} {v : Roll F B} {W : Type} [AddCommGroup W] [Module R W]

/-- Ticket data on a particular payload and its required incidences. -/
def Embark [Fintype B] (p : Panel K) (J : Finset ℕ) (z : ℕ) (v : Roll F B)
    (t : Roll F MonoT) (t' : Roll X MonoT) (sp : F.Spin)
    (f : W →ₗ[R] Ship X B S) (coin : ℕ → ℕ → Seam K → W → Prop) : Prop :=
  ∃ r : Crossing F X B S,
    (∀ x k, Star (· ∈ J) x k → ∀ u a, (u,a) ∈ r x k → Twin S t t' p z u a) ∧
    ∀ w,
    (∀ x ∈ J, ∃ u : Wharf F B S x ∅,
      (∀ i, u i ∈ sp.dot ∅ (port S x) 1) ∧
      ∀ k, Star (· ∈ J) x k → (incident u k, incident (f w x) k) ∈ r x k) ∧
    ∀ x y e, x ∈ J → y ∈ J → x ≠ y → Postcard e → coin x y e w →
      let a := HS.const I e
      ∃ u, (wMove S v x y a u, incident (f w x) _) ∈ r x {seam x y a} ∧
        (wUp S x y _ u, incident (f w y) _) ∈ r y {seam x y a}

def Wiped (t : Roll F MonoT) (z : ℕ) (w : Wharf F B S x k) : Prop :=
  ∀ d e, 0 < d → 0 < e → Dry w d e ∧
    ∀ h, Postcard h → test S t x z k (HS.const I h) d e w = 0

structure Afloat [Fintype B] (J : Finset ℕ) (z : ℕ)
    (v : Roll F B) (t : Roll F MonoT) (sp : F.Spin)
    (need : ℕ → ℕ → Seam K → Prop) (s : Ship F B S) : Prop where
  dot x : x ∈ J → ∀ i, s x i ∈ sp.dot ∅ (port S x) 1
  edges x y a : x ∈ J → y ∈ J → x ≠ y → Postcard a → need x y a → ∃ w,
    Wiped t z (incident (s x) _ - wMove S v x y (HS.const I a) w) ∧
    Wiped t z (incident (s y) _ - wUp S x y _ w)

private def incidentMap (x : ℕ) (k : Set (HD I K)) :
    Ship F B S →ₗ[R] Wharf F B S x k :=
  LinearMap.pi fun i => ((F.res (Set.empty_subset k) _).H 1).comp
    ((LinearMap.proj i).comp (LinearMap.proj x : Ship F B S →ₗ[R] Wharf F B S x ∅))

private lemma pairs (J : Finset ℕ) (sp : F.Spin) (r : Crossing F X B S)
    (f : W →ₗ[R] Ship X B S) :
    ∃ U : Submodule R (W × Ship F B S), ∀ w s, (w,s) ∈ U ↔ ∀ x ∈ J,
      (∀ i, s x i ∈ sp.dot ∅ (port S x) 1) ∧
      ∀ k, Star (· ∈ J) x k → (incident (s x) k, incident (f w x) k) ∈ r x k := by
  let p := LinearMap.snd R W (Ship F B S)
  let q := f.comp (LinearMap.fst R W (Ship F B S))
  refine ⟨⨅ x, ⨅ (_ : x ∈ J),
    (⨅ i, (sp.dot ∅ (port S x) 1).comap ((LinearMap.proj i).comp ((LinearMap.proj x).comp p))) ⊓
    ⨅ k, ⨅ (_ : Star (· ∈ J) x k), (r x k).comap
      (((incidentMap x k).comp p).prod ((incidentMap x k).comp q)),
    fun w s => ?_⟩
  simp only [Submodule.mem_iInf, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma incident_empty (s : Wharf F B S x ∅) : incident s ∅ = s := by
  have h : F.res (Set.empty_subset ∅) (port S x) = DC.id _ := by
    ext y; exact (F.to_res (Set.empty_subset ∅) (port S x)).map_self y
  funext i
  simp [incident, h]

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  [PaletteAPI K] [ForestTheorem]
  (b : Bay p S J z) (hF : p.Use F)
  (g : t.Glides (Envoy S))
include b hF g

lemma wipe {M : Submodule R (Wharf F B S x k × Wharf X B S x k)}
    (s : Star (· ∈ J) x k)
    (ht : ∀ a y, (a,y) ∈ M → Twin S t t' p z a y)
    {a c y} (h : (a,y) ∈ M) (h' : (c,y) ∈ M) :
    Wiped t z (a-c) := by
  have m := (ht (a-c) 0 (by simpa using M.sub_mem h h')).blank
  exact fun d e hd he => ⟨m.dry b s hF g d he.le,
    fun _ ha => m _ (ha.trial ..) d e hd he⟩

theorem Embark.afloat [Fintype B] {f : W →ₗ[R] Ship X B S}
    {coin : ℕ → ℕ → Seam K → W → Prop}
    (tk : Embark p J z v t t' sp f coin)
    (hX : p.Use X) (g' : t'.Glides (Envoy S)) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module R Y)
      (s : Y →ₗ[R] Ship F B S) (q : Y →ₗ[R] W),
      Function.Surjective q ∧ (∀ y, Afloat J z v t sp (fun i j a => coin i j a (q y)) (s y)) ∧
      (∀ y, ∀ i ∈ J, f (q y) i = 0 → Wiped t z (s y i)) ∧
      ∀ x ∈ J, ∀ᶠ d in atTop, ∀ y (e l c : ℝ), 0 ≤ e → d < l → e < c →
        Dry (s y x) l c → Dry (f (q y) x) d e := by
  obtain ⟨r,tr,m⟩ := tk
  obtain ⟨U,mem⟩ := pairs J sp r f
  refine ⟨U, inferInstance, inferInstance, (LinearMap.snd ..).comp U.subtype,
    (LinearMap.fst ..).comp U.subtype, ?_, ?_, ?_, ?_⟩
  · intro w
    choose! v hv using (m w).1
    exact ⟨⟨(w,v), (mem ..).mpr hv⟩, rfl⟩
  · rintro ⟨⟨w,s⟩,hs⟩
    change Afloat _ _ _ _ _ (fun i j a => coin i j a w) s
    have h := (mem ..).mp hs
    refine ⟨fun i hi => (h i hi).1, fun i j a hi hj hij ha need => ?_⟩
    obtain ⟨e,i0,j0⟩ := (m w).2 i j a hi hj hij ha need
    have mail : Mail (HS.const I a) := ⟨a,ha,rfl⟩
    have si : Star (· ∈ J) i _ := .root i j _ hi hj hij mail
    have sj : Star (· ∈ J) j _ := .leaf i j _ hi hj hij mail
    exact ⟨e, wipe b hF g si (tr _ _ si) ((h i hi).2 _ si) i0,
      wipe b hF g sj (tr _ _ sj) ((h j hj).2 _ sj) j0⟩
  · rintro ⟨⟨w,s⟩,hs⟩ i hi zero
    change f w i = 0 at zero
    have si : Star (I := I) (K := K) (· ∈ J) i ∅ := .vertex i hi
    have h := ((mem ..).mp hs i hi).2 ∅ si
    rw [incident_empty, incident_empty, zero] at h
    change Wiped _ _ (s i)
    simpa using wipe b hF g si (tr _ _ si) h ((r i ∅).zero_mem : (0,0) ∈ r i ∅)
  · intro x hx
    have si : Star (I := I) (K := K) (· ∈ J) x ∅ := .vertex x hx
    filter_upwards [b.sync (B := B) si hX g g'] with d pull
    rintro ⟨⟨w,s⟩,hs⟩ e l c he hdl hec dry
    have h := ((mem ..).mp hs x hx).2 ∅ si
    rw [incident_empty, incident_empty] at h
    exact pull _ _ e l c he hdl hec (tr _ _ si _ _ h) dry

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
