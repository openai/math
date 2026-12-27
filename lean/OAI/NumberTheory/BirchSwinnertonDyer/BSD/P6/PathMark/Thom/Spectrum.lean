module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows

/-!
# Weight exclusion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate

open CategoryTheory ExtQ Function Mesh Cord
open scoped TensorProduct

variable {G : Mesh} {v : G.V} {A B C : Cord G} {r : ℤ}

def NoRay (A : Cord G) (v : G.V) (r : ℤ) : Prop :=
  ∀ e : G.E v v, (G.wave e : ℂ) = 6⁻¹ → ∀ x,
    A.fly e x = (6^r : ℂ) • x → x = 0

lemma NoRay.mono (h : NoRay A v r)
    {f} (hf : B.Hom A f) (i : Injective (f v)) :
    NoRay B v r := by
  intro e w x y
  apply (BC.injective_bc ℂ).mpr i
  rw [map_zero]
  exact h e w _ (by rw [← hf.comm,y,map_smul])

lemma NoRay.mid (a : NoRay A v r) (c : NoRay C v r)
    {f} (hf : A.Hom B f) {g} (hg : B.Hom C g) (h : Exact (f v) (g v)) :
    NoRay B v r := by
  intro e w x y
  have h' : Exact ((f v).baseChange ℂ) ((g v).baseChange ℂ) := by
    rw [LinearMap.exact_iff, ← BC.bc_ker, ← BC.bc_range,h.linearMap_ker_eq]
  obtain ⟨z,rfl⟩ := (h' x).mp (c e w _ (by rw [← hg.comm,y,map_smul]))
  let p := (A.fly e).toLinearMap - (6^r : ℂ) • LinearMap.id
  have i : Injective p := (injective_iff_map_eq_zero p).mpr fun t ht =>
    a e w t (sub_eq_zero.mp ht)
  let k := LinearMap.ker ((f v).baseChange ℂ)
  have s (t) (ht : t ∈ k) : p t ∈ k := by
    rw [show p t = A.fly e t - (6^r : ℂ) • t from rfl]
    exact k.sub_mem (LinearMap.mem_ker.mpr (by rw [hf.comm,LinearMap.mem_ker.mp ht,map_zero])) (k.smul_mem _ ht)
  have i' : Injective (p.restrict s) := fun _ _ d => Subtype.ext (i (congrArg Subtype.val d))
  have hz : p z ∈ k := LinearMap.mem_ker.mpr (by
    rw [show p z = A.fly e z - (6^r : ℂ) • z from rfl, map_sub,map_smul,hf.comm,y,sub_self])
  obtain ⟨t,ht⟩ := LinearMap.surjective_of_injective i' ⟨_,hz⟩
  obtain rfl : t.val = z := i (congrArg Subtype.val ht)
  exact t.property

lemma fromTate_fly (e : G.E v v) (w : (G.wave e : ℂ) = 6⁻¹)
    {f} (hf : (tate G (-r)).Hom A f) :
    A.fly e (emb ℂ (f v (1:ℚ))) = (6^r : ℂ) • emb ℂ (f v (1:ℚ)) := by
  rw [← baseChange_emb, ← hf.comm, twist_fly,w, inv_zpow,zpow_neg,inv_inv,map_smul]
  rfl

lemma NoRay.of_single_color {k : ℤ} (h : k ≠ r)
    (all : ∀ x : A v, ∃ f, (tate G (-k)).Hom A f ∧ f v (1:ℚ) = x) :
    NoRay A v r := by
  intro e w x y
  have signal : A.fly e x = (6^k : ℂ) • x := by
    clear y
    induction x using induction_emb with
    | emb x =>
      obtain ⟨f,hf,rfl⟩ := all x
      exact fromTate_fly e w hf
    | add _ _ s t => rw [map_add,s,t,smul_add]
    | smul _ _ s => rw [map_smul,s,smul_comm]
  have ne : (6^k : ℂ) ≠ 6^r := by
    simpa using Complex.ofReal_injective.ne ((zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 6)).injective.ne h)
  exact (smul_eq_zero.mp (by rw [sub_smul,← y,← signal,sub_self])).resolve_left (sub_ne_zero.mpr ne)

lemma NoRay.zero (h : Subsingleton (A v)) : NoRay A v r :=
  .of_single_color (show r+1 ≠ r by omega) fun _ => ⟨_,hom_zero ..,h.elim ..⟩

variable {R V : Type} [CommRing R]
variable {b : V → R →+* Qbar} {i : V}

lemma NoRay.blocks {X : Cord (geo b)} (h : NoRay X i r) {f}
    (hf : (tate _ (-r)).Hom X f) : f i (1:ℚ) = 0 := by
  obtain ⟨e,w⟩ : ∃ e : (geo b).E i i, ((geo b).wave e : ℂ) = 6⁻¹ :=
    ⟨.loop .F,by rw [geo_wave_loop]; simp [Pulse.wave]⟩
  apply emb_injective ℂ
  rw [map_zero]
  exact h e w _ (fromTate_fly e w hf)

lemma NoRay.bc (a : ℚ →+* R) (D : Dia (QP ℚ)) {n}
    (h : NoRay (D.cordNQ n) () r) :
    NoRay ((D.bc a).cordN b n) i r := by
  have t : NoRay ((D.cordNQ n).restrict (toQ b)) i r :=
    fun _ w => h _ ((congrArg Units.val ((toQ b).wave _)).trans w)
  exact t.mono (D.cordN_toQ a b n).symm (LinearEquiv.injective _)

lemma NoRay.cells (D : Dia (QP R)) (n : ℤ)
    (h : ∀ j, NoRay ((Dia.of (D.X j)).cordN b (n-D.deg j)) i r) :
    NoRay (D.cordN b n) i r := by
  let T := (Sing ℚ).pre (QP.ptFunctor (arch (b i)))
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    exact .zero ⟨fun _ _ => Subtype.ext ((E.ev_subsingleton T).elim ..)⟩
  · intro j
    let S := Dia.of (D.X j)
    exact (h j).mono ((S.down (D.deg j)).cord_B_sliceMap b n _ (by omega))
      (DG.Hom.injective_sliceMap _ (S.ev_down_bijective _ T).1 n _ (by omega))
  · intro X Y Z f g s x z
    exact z.mid x (g.cord_B_slice b n) (f.cord_B_slice b n)
      (DG.exact_iff_slice.mp (s.exact T) n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
