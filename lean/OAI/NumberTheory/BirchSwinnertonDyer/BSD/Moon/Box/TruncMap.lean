module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cut

/-!
# Functoriality of truncation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B C T : Box X} {i j k : ℤ}

namespace Cut

variable {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A} (s : Cut i f g h)
include s

theorem bij_post (t : T.LE j) (e : j+k ≤ i) :
    Function.Bijective ((s.df.post T).slice k) :=
  (s.post T).bijective_sliceMap _ _ _ (t.ge_D s.boundR (by omega)) (t.ge_D s.boundR (by omega))

theorem bij_pre (t : T.GE j) (e : i+k < j) :
    Function.Bijective ((s.dg.pre T).slice k) :=
  (s.pre T).bijective_sliceMap _ _ _ (s.boundL.ge_D t (by omega)) (s.boundL.ge_D t (by omega))

theorem exists_lift (t : T.LE j) (e : j+k ≤ i) {x : T ⟶ B} (dx : Deg k x) :
    ∃ y, Deg k y ∧ y ≫ f = x := by
  obtain ⟨y,h⟩ := (s.bij_post t e).surjective ⟨x,dx⟩
  exact ⟨y.val, y.prop, congrArg Subtype.val h⟩

theorem exists_desc (t : T.GE j) (e : i+k < j) {x : B ⟶ T} (dx : Deg k x) :
    ∃ y, Deg k y ∧ g ≫ y = x := by
  obtain ⟨y,h⟩ := (s.bij_pre t e).surjective ⟨x,dx⟩
  exact ⟨y.val, y.prop, congrArg Subtype.val h⟩

theorem cancel_post (t : T.LE j) {x y : T ⟶ A} (dx : Deg k x) (dy : Deg k y)
    (e : j+k ≤ i+1) (p : x ≫ f = y ≫ f) :
    x = y := by
  have z : Function.Injective ((s.df.post T).slice k) :=
    DG.injective_sliceMap_of_exact (s.post T).left (t.ge_D s.boundR (by omega)) _ _
  exact congrArg Subtype.val (z (a₁:=⟨x,dx⟩) (a₂:=⟨y,dy⟩) (Subtype.ext p))

theorem cancel_pre (t : T.GE j) {x y : C ⟶ T} (dx : Deg k x) (dy : Deg k y)
    (e : i+k ≤ j) (p : g ≫ x = g ≫ y) :
    x = y := by
  have z : Function.Injective ((s.dg.pre T).slice k) :=
    DG.injective_sliceMap_of_exact (s.pre T).left (s.boundL.ge_D t (by omega)) _ _
  exact congrArg Subtype.val (z (a₁:=⟨x,dx⟩) (a₂:=⟨y,dy⟩) (Subtype.ext p))

end Cut

namespace Low

variable {P Q R : DG}

structure Solve (i j : ℤ) (p : P.Hom R) (q : Q.Hom R) where
  m : P →+ Q
  graded : DG.Graded P Q m
  eqn : ∀ ⦃k x⦄, P.Deg k x → i+k ≤ j → q (m x) = p x
  zero : ∀ ⦃k x⦄, P.Deg k x → j < i+k → m x = 0

opaque solve (i j : ℤ) (p : P.Hom R) (q : Q.Hom R)
    (b : ∀ k, i+k ≤ j → Function.Bijective (q.slice k)) : Solve i j p q := by
  let u (k) : P.slice k →+ Q.slice k := if h : i+k ≤ j then
    (AddEquiv.ofBijective _ (b k h)).symm.toAddMonoidHom.comp (p.slice k) else 0
  refine ⟨DG.liftSlice (fun k ↦ (Q.slice k).subtype.comp (u k)), ?_, ?_, ?_⟩
  · intro k x dx
    rw [dx.liftSlice]
    exact (u k ⟨x,dx⟩).prop
  · intro k x dx h
    rw [dx.liftSlice]
    change q (u k ⟨x,dx⟩).val = p x
    unfold u; rw [_root_.dite_eq_left h]
    exact congrArg Subtype.val
      ((AddEquiv.ofBijective _ (b k h)).apply_symm_apply (p.slice k ⟨x,dx⟩))
  · intro k x dx h
    rw [dx.liftSlice]
    unfold u; rw [_root_.dite_eq_right h.not_ge]; rfl

def lower (A B : Box X) (i j : ℤ) :=
  solve i j ((deg_τin i A).pre B) ((deg_τin j B).post (τle i A))
    (fun _ h ↦ (τcut j B).bij_post (le_τle i A) h)

def upper (A B : Box X) (i j : ℤ) :=
  solve i j ((deg_τout j B).post A) ((deg_τout i A).pre (τgt j B))
    (fun _ _ ↦ (τcut i A).bij_pre (ge_τgt j B) (by omega))

end Low

variable {f : A ⟶ B} {g : B ⟶ C} {r s : ℤ}

/-- Functorial truncation in degrees `k` such that `i+k ≤ j`; zero in other degrees. -/
def τleMap (i j : ℤ) : (A ⟶ B) →+ (τle i A ⟶ τle j B) :=
  (Low.lower A B i j).m

theorem Deg.τleMap (df : Deg k f) (i j) : Deg k (τleMap i j f) :=
  (Low.lower A B i j).graded df

theorem Deg.τleMap_zero (df : Deg k f) (e : j < i+k) :
    Box.τleMap i j f = 0 :=
  (Low.lower A B i j).zero df e

@[simp] theorem part_τleMap (i j k) (f : A ⟶ B) :
    part k (τleMap i j f) = τleMap i j (part k f) :=
  (Low.lower A B i j).graded.part k f

/-- Functorial truncation in degrees `k` such that `i+k ≤ j`; zero in other degrees. -/
def τgtMap (i j : ℤ) : (A ⟶ B) →+ (τgt i A ⟶ τgt j B) :=
  (Low.upper A B i j).m

theorem Deg.τgtMap (df : Deg k f) (i j) : Deg k (τgtMap i j f) :=
  (Low.upper A B i j).graded df

theorem Deg.τgtMap_zero (df : Deg k f) (e : j < i+k) :
    Box.τgtMap i j f = 0 :=
  (Low.upper A B i j).zero df e

@[simp] theorem part_τgtMap (i j k) (f : A ⟶ B) :
    part k (τgtMap i j f) = τgtMap i j (part k f) :=
  (Low.upper A B i j).graded.part k f

@[reassoc] theorem Deg.τin_nat (df : Deg k f) (e : i+k ≤ j) :
    Box.τleMap i j f ≫ τin j B = τin i A ≫ f :=
  (Low.lower A B i j).eqn df e

@[reassoc] theorem Deg.τout_nat (df : Deg k f) (e : i+k ≤ j) :
    τout i A ≫ Box.τgtMap i j f = f ≫ τout j B :=
  (Low.upper A B i j).eqn df e

theorem τle_ext {x y : τle i A ⟶ τle j B} (dx : Deg k x) (dy : Deg k y)
    (e : i+k ≤ j) (p : x ≫ τin j B = y ≫ τin j B) :
    x = y :=
  (τcut j B).cancel_post (le_τle i A) dx dy (by omega) p

theorem τgt_ext {x y : τgt i A ⟶ τgt j B} (dx : Deg k x) (dy : Deg k y)
    (e : i+k ≤ j) (p : τout i A ≫ x = τout i A ≫ y) :
    x = y :=
  (τcut i A).cancel_pre (ge_τgt j B) dx dy (by omega) p

@[simp] theorem τleMap_id (A : Box X) (i) : τleMap i i (𝟙 A) = 𝟙 _ :=
  τle_ext ((deg_id _).τleMap ..) (deg_id _) (by simp)
    (by rw [(deg_id _).τin_nat (by simp),Category.comp_id,Category.id_comp])

@[simp] theorem τgtMap_id (A : Box X) (i) : τgtMap i i (𝟙 A) = 𝟙 _ :=
  τgt_ext ((deg_id _).τgtMap ..) (deg_id _) (by simp)
    (by rw [(deg_id _).τout_nat (by simp),Category.comp_id,Category.id_comp])

@[reassoc] theorem τleMap_comp (df : Deg r f) (dg : Deg s g)
    (e : i+r ≤ j) (e' : j+s ≤ k) :
    τleMap i k (f ≫ g) = τleMap i j f ≫ τleMap j k g := by
  apply τle_ext ((df.comp dg).τleMap ..) ((df.τleMap ..).comp (dg.τleMap ..)) (by omega)
  rw [(df.comp dg).τin_nat (by omega),Category.assoc,dg.τin_nat e',df.τin_nat_assoc e]

@[reassoc] theorem τgtMap_comp (df : Deg r f) (dg : Deg s g)
    (e : i+r ≤ j) (e' : j+s ≤ k) :
    τgtMap i k (f ≫ g) = τgtMap i j f ≫ τgtMap j k g := by
  apply τgt_ext ((df.comp dg).τgtMap ..) ((df.τgtMap ..).comp (dg.τgtMap ..)) (by omega)
  rw [(df.comp dg).τout_nat (by omega),Category.assoc,df.τout_nat_assoc e,dg.τout_nat e']

@[reassoc] theorem τleMap_comp₀ (df : Deg 0 f) (dg : Deg 0 g) (i) :
    τleMap i i (f ≫ g) = τleMap i i f ≫ τleMap i i g :=
  τleMap_comp df dg (by simp) (by simp)

theorem isIso_τleMap (df : Deg k f) [IsIso f] (e : i+k = j) :
    IsIso (τleMap i j f) := by
  have h : j + -k ≤ i := by omega
  refine ⟨τleMap j i (inv f), ?_, ?_⟩
  · rw [← τleMap_comp df df.inv e.le h, IsIso.hom_inv_id, τleMap_id]
  · rw [← τleMap_comp df.inv df h e.le, IsIso.inv_hom_id, τleMap_id]

@[reassoc] theorem τgtMap_comp₀ (df : Deg 0 f) (dg : Deg 0 g) (i) :
    τgtMap i i (f ≫ g) = τgtMap i i f ≫ τgtMap i i g :=
  τgtMap_comp df dg (by simp) (by simp)

theorem isIso_τgtMap (df : Deg k f) [IsIso f] (e : i+k = j) :
    IsIso (τgtMap i j f) := by
  have h : j + -k ≤ i := by omega
  refine ⟨τgtMap j i (inv f), ?_, ?_⟩
  · rw [← τgtMap_comp df df.inv e.le h, IsIso.hom_inv_id, τgtMap_id]
  · rw [← τgtMap_comp df.inv df h e.le, IsIso.inv_hom_id, τgtMap_id]

theorem pb_τleMap (p : Y ⟶ X) (i j) (f : A ⟶ B) :
    pb p (τleMap i j f) = τleMap i j (pb p f) := by
  induction f using hom_induction with
  | add => simp [*]
  | deg k f d =>
    by_cases e : i+k ≤ j
    · refine τle_ext (A:=pull p A) (B:=pull p B)
        ((d.τleMap i j).pb p) ((d.pb p).τleMap i j) e ?_
      rw [(d.pb p).τin_nat e,← pb_τin,← pb_comp,d.τin_nat e,pb_comp,pb_τin]
    · rw [d.τleMap_zero (by omega),(d.pb p).τleMap_zero (by omega),map_zero]

theorem pb_τgtMap (p : Y ⟶ X) (i j) (f : A ⟶ B) :
    pb p (τgtMap i j f) = τgtMap i j (pb p f) := by
  induction f using hom_induction with
  | add => simp [*]
  | deg k f d =>
    by_cases e : i+k ≤ j
    · refine τgt_ext (A:=pull p A) (B:=pull p B)
        ((d.τgtMap i j).pb p) ((d.pb p).τgtMap i j) e ?_
      rw [(d.pb p).τout_nat e,← pb_τout,← pb_comp,d.τout_nat e,pb_comp,pb_τout]
    · rw [d.τgtMap_zero (by omega),(d.pb p).τgtMap_zero (by omega),map_zero]

namespace RawMap.Closed
variable {u : A.raw B}

theorem τleMap_dcl (cu : u.Closed k) (e : i+k ≤ j) :
    τleMap i j (dcl u) = dcl ((A.tau i).restrict (B.tau j) u (cu.mem_tau e)) := by
  have c := (A.tau i).closed_restrict (B.tau j) u (cu.mem_tau e) cu
  apply τle_ext (cu.deg_dcl.τleMap ..) c.deg_dcl e
  rw [cu.deg_dcl.τin_nat e,τin,τin, ← (B.tau j).closed_ι.dcl_comp c,
    ← cu.dcl_comp (A.tau i).closed_ι]
  rfl

theorem τgtMap_dcl (cu : u.Closed k) (e : i+k ≤ j) :
    τgtMap i j (dcl u) = dcl ((A.tau i).mapQ (B.tau j) u (cu.mem_tau e)) := by
  have c := (A.tau i).closed_mapQ (B.tau j) u (cu.mem_tau e) cu
  apply τgt_ext (cu.deg_dcl.τgtMap ..) c.deg_dcl e
  rw [cu.deg_dcl.τout_nat e,τout,τout, ← c.dcl_comp (A.tau i).closed_π,
    ← (B.tau j).closed_π.dcl_comp cu]
  rfl

private theorem δ_dcl (cu : u.Closed k) (e : i+k ≤ j) :
    τδ i A ≫ τleMap i j (dcl u) = tw k (τgtMap i j (dcl u) ≫ τδ j B) := by
  rw [cu.τleMap_dcl e,cu.τgtMap_dcl e]
  exact (A.tau i).ses.δ_nat_tw (B.tau j).ses
    ((A.tau i).closed_restrict _ _ _ cu) cu ((A.tau i).closed_mapQ _ _ _ cu) rfl rfl

end RawMap.Closed

@[reassoc] theorem τδ_nat (df : Deg k f) (e : i+k ≤ j) :
    τδ i A ≫ τleMap i j f = tw k (τgtMap i j f ≫ τδ j B) := by
  obtain ⟨u,cu,p⟩ := df.exists_rep
  have z : j+0 = j := add_zero _
  have := isIso_τleMap (deg_dcl_embed B) z
  rw [← cancel_mono (τleMap j j (dcl B.embed)), Category.assoc,
    ← τleMap_comp df (deg_dcl_embed B) e z.le, ← p, cu.δ_dcl e, p,
    τgtMap_comp df (deg_dcl_embed B) e z.le, tw_comp, Category.assoc,
    Category.assoc, B.closed_embed.δ_dcl z.le]
  rfl

theorem odd_τleMap (i j) (f : A ⟶ B) :
    odd (τleMap i j f) = τleMap i j (odd f) :=
  (Low.lower A B i j).graded.odd _

theorem odd_τgtMap (i j) (f : A ⟶ B) :
    odd (τgtMap i j f) = τgtMap i j (odd f) :=
  (Low.upper A B i j).graded.odd _

@[reassoc] theorem τδ_map (f : A ⟶ B) (i j) :
    τδ i A ≫ τleMap i j f = odd (τgtMap i j f) ≫ τδ j B := by
  induction f using hom_induction with
  | add => simp [Preadditive.comp_add,Preadditive.add_comp, *]
  | deg k f d =>
    by_cases e : i+k ≤ j
    · rw [τδ_nat d e,(d.τgtMap i j).odd,tw_comp]
    · rw [d.τleMap_zero (by omega),d.τgtMap_zero (by omega)]; simp

@[reassoc] theorem τδ_nat₀ (df : Deg 0 f) (i) :
    τδ i A ≫ τleMap i i f = τgtMap i i f ≫ τδ i B :=
  τδ_nat df (by simp)

@[reassoc] theorem τin_nat₀ (df : Deg 0 f) (i) :
    τleMap i i f ≫ τin i B = τin i A ≫ f :=
  df.τin_nat (by simp)

@[reassoc] theorem τout_nat₀ (df : Deg 0 f) (i) :
    τout i A ≫ τgtMap i i f = f ≫ τout i B :=
  df.τout_nat (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
