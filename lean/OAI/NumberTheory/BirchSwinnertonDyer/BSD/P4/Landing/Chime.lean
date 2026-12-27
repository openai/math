module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Carillon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Singer

/-!
# Realized finite arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Sound Shore Depth Log

variable {R : Realization} {p : Nat.Primes}

set_option maxHeartbeats 30000
open SharedCat Frac Preadditive

variable (p) {X Y Z : Raw R.A}

section integral

def powerFi (f : bell p X ⟶ bell p Y) : (power R p).obj X ⟶ (power R p).obj Y :=
  limMap ({
    app n := rawFiMap p n f
    naturality _ _ h := rawFiMap_map p h f
  } : (powerEval R p).flip.obj X ⟶ (powerEval R p).flip.obj Y)

lemma powerFi_π (f : bell p X ⟶ bell p Y) (n : ℕᵒᵖ) :
    powerFi p f ≫ sampleπ p Y n = sampleπ p X n ≫ rawFiMap p n f := by
  erw [powerFi, sampleπ, limMap_π]; rfl

lemma powerFi_comp (f : bell p X ⟶ bell p Y) (g : bell p Y ⟶ bell p Z) :
    powerFi p (f ≫ g) = powerFi p f ≫ powerFi p g := by
  refine sample_ext p fun n => ?_
  rw [assoc,powerFi_π,powerFi_π,← assoc (powerFi p f),powerFi_π,assoc,rawFiMap_comp]

lemma powerFi_add (f g : bell p X ⟶ bell p Y) :
    powerFi p (f+g) = powerFi p f + powerFi p g := by
  refine sample_ext p fun n => ?_
  rw [add_comp,powerFi_π,powerFi_π,powerFi_π,rawFiMap_add,comp_add]

lemma powerFi_floor (f : X ⟶ Y) :
    powerFi p ((R.floorF p).map f) = (power R p).map f := by
  refine sample_ext p fun n => ?_
  rw [powerFi_π,sample_natural,rawFiMap_floor]

end integral

lemma berg_nsmul_bij {W : R.sat.RAb} {n : ℕ} (hn : 0 < n) :
    Function.Bijective (fun f : W ⟶ berg p X => n • f) := by
  have i := (isLocal_none_iff _).mp ((obeys R p).rational ((gem R).obj X)) n hn
  constructor
  · intro f g h
    rw [← cancel_mono (n • 𝟙 (berg p X)),comp_nsmul,comp_nsmul,comp_id,comp_id]
    exact h
  · intro f
    refine ⟨f ≫ inv (n • 𝟙 _), ?_⟩
    dsimp only
    rw [← comp_id (f ≫ _),← comp_nsmul,assoc,IsIso.inv_hom_id,comp_id]

lemma shell_ext {f g : berg p X ⟶ berg p Y}
    (e : (shell p X).i ≫ f = (shell p X).i ≫ g) : f = g :=
  (shell_tie p X).hull.ext (shell_tie p Y).hull.loc e

def clang (f : bell p X ⟶ bell p Y) : berg p X ⟶ berg p Y :=
  (shell_tie p X).hull.desc (shell_tie p Y).hull.loc (powerFi p f ≫ (shell p Y).i)

lemma clang_shell (f : bell p X ⟶ bell p Y) :
    (shell p X).i ≫ clang p f = powerFi p f ≫ (shell p Y).i :=
  (shell_tie p X).hull.comp_desc ..

lemma clang_comp (f : bell p X ⟶ bell p Y) (g : bell p Y ⟶ bell p Z) :
    clang p (f ≫ g) = clang p f ≫ clang p g := by
  apply shell_ext
  rw [←assoc,clang_shell,clang_shell,assoc,clang_shell,powerFi_comp,assoc]

lemma clang_add (f g : bell p X ⟶ bell p Y) :
    clang p (f+g) = clang p f + clang p g := by
  apply shell_ext
  rw [comp_add,clang_shell,clang_shell,clang_shell,powerFi_add,add_comp]

lemma clang_nsmul (n : ℕ) (f : bell p X ⟶ bell p Y) :
    clang p (n • f) = n • clang p f :=
  map_nsmul (AddMonoidHom.mk' _ (clang_add p)) n f

lemma clang_floor (f : X ⟶ Y) :
    clang p ((R.floorF p).map f) = (keel R p).rev.map ((gem R).map f) := by
  apply shell_ext
  rw [clang_shell,powerFi_floor]
  exact (shellMoor R p).naturality f

lemma bridgeF_exists (a : X.finite p ⟶ Y.finite p) :
    ∃ f : berg p X ⟶ berg p Y,
      ∀ (n : ℕ) b, peal p b = n • a → clang p b = n • f := by
  obtain ⟨m,h,c,e⟩ := peal_clear p a
  obtain ⟨f, hf : m • _ = _⟩ := (berg_nsmul_bij p h).2 (clang p c)
  refine ⟨f, fun n b d => (berg_nsmul_bij p h).1 ?_⟩
  have k : m • b = n • c := peal_inj p (by rw [peal_nsmul,peal_nsmul,d,e,smul_comm])
  dsimp only
  rw [← clang_nsmul,k,clang_nsmul,← hf,smul_comm]

/-- Realized finite arrows, via integral powers after clearing a denominator. -/
def bridgeF (a : X.finite p ⟶ Y.finite p) : berg p X ⟶ berg p Y :=
  (bridgeF_exists p a).choose

lemma clang_eq {a : X.finite p ⟶ Y.finite p} {b : bell p X ⟶ bell p Y} {n : ℕ}
    (e : peal p b = n • a) :
    clang p b = n • bridgeF p a :=
  (bridgeF_exists p a).choose_spec n b e

lemma bridgeF_peal (b : bell p X ⟶ bell p Y) :
    bridgeF p (peal p b) = clang p b := by
  simpa using (clang_eq p (one_smul ℕ (peal p b)).symm).symm

lemma bridgeF_comp (a : X.finite p ⟶ Y.finite p) (b : Y.finite p ⟶ Z.finite p) :
    bridgeF p (a ≫ b) = bridgeF p a ≫ bridgeF p b := by
  obtain ⟨n,h,c,e⟩ := peal_clear p a
  obtain ⟨m,k,d,l⟩ := peal_clear p b
  have z : peal p (c ≫ d) = (n*m) • (a ≫ b) := by
    rw [peal_comp,e,l,nsmul_comp,comp_nsmul,mul_smul]
  refine (berg_nsmul_bij p (mul_pos h k)).1 ?_
  dsimp only
  rw [← clang_eq p z,clang_comp,clang_eq p e,clang_eq p l,nsmul_comp,comp_nsmul,mul_smul]

lemma bridgeF_add (a b : X.finite p ⟶ Y.finite p) :
    bridgeF p (a+b) = bridgeF p a + bridgeF p b := by
  obtain ⟨n,h,c,e⟩ := peal_clear p a
  obtain ⟨m,k,d,l⟩ := peal_clear p b
  have z : peal p (m • c + n • d) = (n*m) • (a+b) := by
    rw [peal_add,peal_nsmul,peal_nsmul,e,l,smul_add (n*m) a b,mul_smul,mul_smul,smul_comm m n]
  refine (berg_nsmul_bij p (mul_pos h k)).1 ?_
  dsimp only
  rw [← clang_eq p z,clang_add,clang_nsmul,clang_nsmul,clang_eq p e,clang_eq p l,
    smul_add,mul_smul,mul_smul,smul_comm m n]

def bridgeFAdd (X Y : Raw R.A) :
    (X.finite p ⟶ Y.finite p) →+ (berg p X ⟶ berg p Y) :=
  AddMonoidHom.mk' _ (bridgeF_add p)

lemma bridgeF_zero : bridgeF p (0 : X.finite p ⟶ Y.finite p) = 0 :=
  map_zero (bridgeFAdd p X Y)

lemma bridgeF_neg (a : X.finite p ⟶ Y.finite p) :
    bridgeF p (-a) = -bridgeF p a :=
  map_neg (bridgeFAdd p X Y) _

lemma bridgeF_nsmul (a : X.finite p ⟶ Y.finite p) (n : ℕ) :
    bridgeF p (n • a) = n • bridgeF p a :=
  map_nsmul (bridgeFAdd p X Y) _ _

lemma bridgeF_finite (a : X ⟶ Y) :
    bridgeF p (a.finite p) = (keel R p).rev.map ((gem R).map a) := by
  rw [← peal_floor,bridgeF_peal,clang_floor]

lemma bridgeF_id (X : Raw R.A) :
    bridgeF p (𝟙 (X.finite p)) = 𝟙 (berg p X) := by
  rw [← Proj.Hom.finite_id,bridgeF_finite,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]

/-- Samplewise agreement up to a common denominator. -/
lemma bridgeF_sample {W : R.sat.RAb}
    {u : W ⟶ (power R p).obj X} {v : W ⟶ (power R p).obj Y}
    (a : X.finite p ⟶ Z.finite p) (b : Y.finite p ⟶ Z.finite p)
    (d : bell p X ⟶ bell p Y)
    {n : ℕ} (h : 0 < n)
    (e : peal p d ≫ b = n • a)
    (g : ∀ i,
      u ≫ sampleπ p X i ≫ rawFiMap p i d =
        n • (v ≫ sampleπ p Y i)) :
    u ≫ (shell p X).i ≫ bridgeF p a = v ≫ (shell p Y).i ≫ bridgeF p b := by
  have w : u ≫ powerFi p d = n • v := by
    refine sample_ext p fun i => ?_
    rw [assoc,powerFi_π,nsmul_comp,g]
  refine (berg_nsmul_bij p h).1 ?_
  dsimp only
  rw [←comp_nsmul,←comp_nsmul,←bridgeF_nsmul,← e,bridgeF_comp,bridgeF_peal,
    ← assoc _ (clang p d), clang_shell, assoc (powerFi p d), ← assoc u, w, nsmul_comp]


lemma bridge_nsmul (a : X.rational ⟶ Y.rational) (n : ℕ) :
    bridge p (n • a) = n • bridge p a := by
  rw [bridge,Proj.Hom.bulb_nsmul]
  exact (keel R p).rev.map_nsmul

lemma bridge_finite (a : X.rational ⟶ Y.rational) :
    bridgeF p (a.toFinite p) = bridge p a := by
  obtain ⟨n,hn,f,e⟩ := Proj.Hom.clear_to_integral a
  refine (berg_nsmul_bij p hn).1 ?_
  dsimp only
  rw [← bridgeF_nsmul, ← bridge_nsmul, ← Proj.Hom.toFinite_nsmul, ← e,
    Proj.Hom.rational_toFinite, bridgeF_finite]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
