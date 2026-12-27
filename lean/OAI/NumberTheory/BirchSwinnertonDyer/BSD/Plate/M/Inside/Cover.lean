module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Reduced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Combine

/-!
# Covers, kernels and good roofs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open Function

variable {A K X Y Z : Obj}

namespace Raw

open Dia

lemma b_up (X : Obj) (i) : Bijective (b (X.up i)) := by
  have h := congrArg b (X.down_up i)
  have k := congrArg b (X.up_down i)
  simp only [b_rez,b_seq,b_id] at h k
  have h' : LeftInverse (b (X.down i)) (b (X.up i)) := fun x => DFunLike.congr_fun h x
  have k' : RightInverse (b (X.down i)) (b (X.up i)) := fun x => DFunLike.congr_fun k x
  exact ⟨h'.injective,k'.surjective⟩

/-- Fiber of a raw arrow. -/
abbrev fiber (s : A ⟶ᵈ X) : Obj := s.cone.raise (-1)

def cut (s : A ⟶ᵈ X) : fiber s ⟶ᵈ A :=
  ((s.cone.up (-1)).seq s.π).rez 0 (by decide)

lemma cut_mat (s : A ⟶ᵈ X) : (cut s).mat = s.π.mat := DMat.id_seq s.π.mat

lemma cut_map {s : A ⟶ᵈ X} {t : K ⟶ᵈ Y}
    (x : A ⟶ᵈ K) (y : X ⟶ᵈ Y) (sq : s ≫ᵈ y = x ≫ᵈ t) :
    ∃ u, cut s ≫ᵈ x = u ≫ᵈ cut t := by
  refine ⟨(coneMap x y sq).raise (-1), Hom.ext ?_⟩
  rw [Dia.Hom.mat_post,Dia.Hom.mat_post,cut_mat,cut_mat]
  exact (congrArg Hom.mat (coneMap_π x y sq)).symm

lemma cut_back {s : A ⟶ᵈ X} (hs : (b s).Sect) :
    CM.Back (b s) (b (cut s)) := by
  have ex₁ : Exact (b s) (b s.π) := s.lesBQ.middle
  have ex₂ : Exact (b s.π) (b s.ι) := s.lesBQ.right
  have ex₃ : Exact (b s.ι) (b s) := s.lesBQ.left
  rw [cut,b_rez,b_seq]
  refine ⟨hs, fun a => ?_, ?_⟩
  · rw [← ex₁,CM.comp_apply,← (b_up s.cone (-1)).1.eq_iff (a := b s.π a),map_zero]
  · change Surjective (b (s.cone.up (-1)) ∘ b s.π)
    refine (b_up s.cone (-1)).2.comp ?_
    intro x
    refine (ex₂ x).mp (hs.inj ?_)
    rw [map_zero]
    exact (ex₃ _).mpr ⟨x,rfl⟩

end Raw

namespace Red

open Dia

/-- Split monic pull. -/
def Cover (s : Red A X) := s.b.Sect

lemma Cover.sect {s : Red A X} (hs : s.Cover) : s.b.Sect := hs

lemma cover_id (X) : (id X).Cover := by simp [Cover,CM.sect_id]

lemma Cover.comp {s : Red A X} {t : Red X Y} (hs : s.Cover) (ht : t.Cover) :
    (s ≫ʳ t).Cover := by
  rw [Cover,b_comp]
  exact hs.sect.comp ht.sect

lemma Cover.of_comp {s : Red A X} {t : Red X Y} (h : (s ≫ʳ t).Cover) : t.Cover := by
  rw [Cover,b_comp] at h
  exact h.of_comp

lemma Cover.cancel {s : Red A X} (hs : s.Cover) {f g : Red X Y}
    (h : s ≫ʳ f = s ≫ʳ g) : f = g := by
  have z : s ≫ʳ (f-g) = 0 := by rw [comp_sub,h,sub_self]
  have b₀ : (f-g).b = 0 := hs.sect.cancel (by rw [← b_comp,z,b_zero,CM.comp_zero])
  apply sub_eq_zero.mp
  exact detect b₀ (hs.sect.push (by rw [← edge_right _ b₀,z,edge_zero,map_zero]))

/-- A kernel of a cover. (No universal property intended.) -/
structure Ker (k : Red K A) (s : Red A X) : Prop where
  zero : k ≫ʳ s = 0
  back : CM.Back s.b k.b

open Raw (cut fiber cut_back cut_map)

/-- The kernel of identity has trivial Betti. -/
lemma cut_id (X : Obj) : q (cut X.id) = 0 := by
  have h := cut_back (s := X.id) (by simp [Raw.b_id,CM.sect_id])
  have e : Raw.b (cut X.id) = 0 := by simpa using h.zero
  have id₀ : CM.id (H (fiber X.id)) = 0 := by
    obtain ⟨_,_,_,_,k⟩ := h.contracting
    rw [← k,e,CM.zero_comp]
  exact q_zero.mpr ⟨e, by rw [← CM.id_push (Raw.edge _), id₀, CM.zero_push]⟩

lemma cut_ker {s : A ⟶ᵈ X} (h : (q s).Cover) :
    Ker (q (cut s)) (q s) := by
  rw [Cover,b_q] at h
  obtain ⟨u,p⟩ := cut_map (s := s) (t := X.id) s X.id rfl
  constructor
  · rw [q_comp,p,← q_comp,cut_id,comp_zero]
  · rw [b_q,b_q]
    exact cut_back h

lemma Cover.kernel {s : Red A X} (hs : s.Cover) :
    ∃ K, ∃ k : Red K A, Ker k s := by
  obtain ⟨s,rfl⟩ := surj s
  exact ⟨_,_,cut_ker hs⟩

lemma Cover.ore {s : Red A X} (hs : s.Cover) (a : Red Z X) :
    ∃ P, ∃ u : Red P Z, ∃ v : Red P A, u.Cover ∧ u ≫ʳ a = v ≫ʳ s := by
  let i := q (A.inl Z)
  let j := q (A.inr Z)
  let p := q (A.plusFst Z)
  let r := q (A.plusSnd Z)
  let t := p ≫ʳ s - r ≫ʳ a
  have ip : i ≫ʳ p = id A := by simp [i,p,id]
  have ir : i ≫ʳ r = 0 := by simp [i,r]
  have jr : j ≫ʳ r = id Z := by simp [j,r,id]
  have it : i ≫ʳ t = s := by simp [t,← assoc,ip,ir]
  have ht : t.Cover := Cover.of_comp (s := i) (by rwa [it])
  obtain ⟨P,k,hk⟩ := ht.kernel
  refine ⟨P,k ≫ʳ r,k ≫ʳ p,?_,?_⟩
  · obtain ⟨f,hf⟩ := hs
    let m := j.b - (j.b ⊚ t.b) ⊚ f ⊚ i.b
    have hm : m ⊚ t.b = 0 := by
      unfold m
      rw [CM.sub_comp, CM.assoc (_ ⊚ _), CM.assoc f, ← b_comp i, it, hf, CM.comp_id, sub_self]
    obtain ⟨d,hd⟩ := hk.back.desc m hm
    refine ⟨d,?_⟩
    rw [b_comp,← CM.assoc,hd]
    simp [m,CM.assoc,← b_comp,jr,ir]
  · symm
    rw [assoc,assoc,← sub_eq_zero,← comp_sub]
    exact hk.zero

/-! Good roofs. -/

/-- The pull and edge equations at a pair on a putative effective arrow. -/
structure Sound (f : H Y ⇒ᶜ H X) (s : Red A X) (t : Red A Y) : Prop where
  beta : t.b = s.b ⊚ f
  jet : s.b = 0 → t.edge = f.pull s.edge

namespace Sound

variable {f : CM (H Y) (H X)} {s : Red A X} {t : Red A Y}

lemma ghost (h : Sound f s t) (z : s.b = 0) : t.b = 0 := by
  rw [h.beta,z,CM.zero_comp]

lemma zero (h : Sound f s t) (z : s = 0) : t = 0 := by
  subst s
  exact detect (h.ghost b_zero) (by rw [h.jet b_zero,edge_zero,map_zero])

lemma reflect {u : Red K A} (hu : u.Cover) (h : Sound f (u ≫ʳ s) (u ≫ʳ t)) :
    Sound f s t := by
  have e : t.b = s.b ⊚ f := hu.sect.cancel (by rw [← b_comp,h.beta,b_comp,CM.assoc])
  refine ⟨e,fun z => hu.sect.push ?_⟩
  rw [← edge_right _ (show t.b = 0 by rw [e,z,CM.zero_comp]),
    h.jet (by simp [z]), edge_right _ z, CM.push_pull]

lemma flip {g : H X ⇒ᶜ H Y} (hi : f ⊚ g = CM.id _) (h : Sound f s t) : Sound g t s := by
  have e : s.b = t.b ⊚ g := by rw [h.beta,CM.assoc,hi,CM.comp_id]
  exact ⟨e,fun z => by rw [h.jet (by rw [e,z,CM.zero_comp]), CM.pull_pull,hi,CM.id_pull]⟩

end Sound

/-- Good condition on a roof, separate from the cover requirement. -/
def Good (f : H Y ⇒ᶜ H X) (s : Red A X) (t : Red A Y) :=
  ∀ {Z} (a : Red Z A), Sound f (a ≫ʳ s) (a ≫ʳ t)

lemma Good.base {f : H Y ⇒ᶜ H X} {s : Red A X} {t : Red A Y} (h : Good f s t) :
    Sound f s t := by simpa using h (id A)

lemma Good.unique {f : H Y ⇒ᶜ H X} {s : Red A X} {t : Red A Y} (h : Good f s t)
    {a c : Red Z A} (e : a ≫ʳ s = c ≫ʳ s) : a ≫ʳ t = c ≫ʳ t := by
  rw [← sub_eq_zero,← sub_comp]
  exact (h _).zero (by rw [sub_comp,e,sub_self])

/-- Kernel trick: one test for goodness. -/
lemma Ker.good {s : Red A X} {k : Red K A} (hk : Ker k s)
    {t : Red A Y} (z : k ≫ʳ t = 0) :
    ∃ f, Good f s t := by
  obtain ⟨f,hf⟩ := hk.back.lift t.b (by rw [← b_comp,z,b_zero])

  let i := q (X.inl Y)
  let j := q (X.inr Y)
  let p := q (X.plusFst Y)
  let r := q (X.plusSnd Y)
  let h := s ≫ʳ i + t ≫ʳ j
  have hp : h ≫ʳ p = s := by simp [h,i,j,p,assoc,← show id X = q X.id from rfl]
  have hr : h ≫ʳ r = t := by simp [h,i,j,r,assoc,← show id Y = q Y.id from rfl]
  have kh : k ≫ʳ h = 0 := by
    simp [h,← assoc,hk.zero,z]
  have ex : Exact h.b k.b := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := (hk.back.ex x).mp hx
      exact ⟨p.b y, by rw [← hp, b_comp,CM.comp_apply]⟩
    · rintro ⟨y,rfl⟩
      rw [← CM.comp_apply,← b_comp,kh,b_zero,CM.zero_apply]

  -- The class (-f,1) lifts through cohomology of the cone.
  have hm : h.b ⊚ (r.b - p.b ⊚ f) = 0 := by
    rw [CM.comp_sub,← CM.assoc,← b_comp,← b_comp,hp,hr,hf,sub_self]
  refine ⟨f,fun a => ?_⟩
  have e : (a ≫ʳ t).b = (a ≫ʳ s).b ⊚ f := by rw [b_comp,b_comp,CM.assoc,hf]
  refine ⟨e,fun x => ?_⟩
  have gh : (a ≫ʳ h).b = 0 := by
    unfold h
    rw [comp_add,← assoc,← assoc a,b_add,b_comp,b_comp _ j,e,x]
    simp
  have van := pull_zero kh ex hk.back.surj _ hm gh
  rwa [CM.sub_pull,← CM.pull_pull,← edge_left gh,← edge_left gh,assoc,hr,
    assoc,hp,sub_eq_zero] at van

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Red
