module
public import OAI.NumberTheory.BSD.RADCOM.C02.Layout
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Max

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Digit

open Layout Function
open scoped Classical

variable {τ : Type} {L : Layout τ} {v : L.idx → ℝ}

@[expose] public def Smooth (v : L.idx → ℝ) {D : L.idx → Type}
    (σ : (∀ t, D t) → Hom L L) : Prop :=
  ∀ (t : L.idx) (d d' : ∀ s, D s), (∀ s, s ≠ t → d s = d' s) →
    ∃ S : Finset L.idx, S.card ≤ 3 ∧ (∀ s ∈ S, v s ≤ v t) ∧
      (∀ s ∉ S, (σ d).e s = (σ d').e s)

def Supp (B : Finset L.idx) (p : Hom L L) : Prop :=
  ∀ s ∉ B, p.e s = s

structure Good (v : L.idx → ℝ) (B : Finset L.idx) {D : L.idx → Type}
    (σ : (∀ t, D t) → Hom L L) : Prop where
  fin : ∀ s, Finite (D s)
  sub : ∀ s ∉ B, Subsingleton (D s)
  supp d : Supp B (σ d)
  surj p : Supp B p → ∃ d, σ d = p
  inj : Injective σ
  smooth : Smooth v σ

variable {B : Finset L.idx} {t : L.idx}

abbrev Dest (B : Finset L.idx) (t : L.idx) :=
  {u // u ∈ B ∧ L.tag u = L.tag t}

def post (p : Hom L L) (u : Dest B t) : Hom L L :=
  p.trans ⟨Equiv.swap t u.1, fun s => by
    by_cases h : s = t
    · subst s; rw [Equiv.swap_apply_left]; exact u.2.2
    by_cases h' : s = u.1
    · subst s; rw [Equiv.swap_apply_right]; exact u.2.2.symm
    rw [Equiv.swap_apply_of_ne_of_ne h h']⟩

lemma post_e (p : Hom L L) (u : Dest B t) (s : L.idx) :
    (post p u).e s = Equiv.swap t u.1 (p.e s) := rfl

lemma post_post (p : Hom L L) (u : Dest B t) :
    post (post p u) u = p := by
  ext
  rw [post_e, post_e, Equiv.swap_apply_self]

lemma Supp.mem_iff {p : Hom L L} (h : Supp B p) {s : L.idx} :
    p.e s ∈ B ↔ s ∈ B := by
  constructor
  · contrapose!
    intro hs; rwa [h s hs]
  · contrapose!
    intro hs; rwa [p.e.injective (h _ hs)] at hs

lemma Supp.erase {p : Hom L L} (h : Supp (B.erase t) p) : Supp B p :=
  fun _ hs => h _ (fun hb => hs (Finset.mem_of_mem_erase hb))

lemma Supp.post {p : Hom L L} (h : Supp B p) (ht : t ∈ B) (u : Dest B t) :
    Supp B (post p u) := by
  intro s hs
  rw [post_e, h s hs]
  exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem ht hs).symm
    (ne_of_mem_of_not_mem u.2.1 hs).symm

variable {D : L.idx → Type} {σ : (∀ s, D s) → Hom L L}

/-- Add a destination digit at slot t. -/
abbrev Larger (D : L.idx → Type) (B : Finset L.idx) (t s : L.idx) : Type :=
  D s × (s = t → Dest B t)

def grow (σ : (∀ s, D s) → Hom L L) (B : Finset L.idx) (t : L.idx)
    (d : ∀ s, Larger D B t s) : Hom L L :=
  post (σ fun s => (d s).1) ((d t).2 rfl)

lemma grow_t (h : Good v (B.erase t) σ) (d : ∀ s, Larger D B t s) :
    (grow σ B t d).e t = ((d t).2 rfl).1 := by
  rw [grow, post_e, h.supp _ t (Finset.notMem_erase _ _), Equiv.swap_apply_left]

lemma grow_inj (h : Good v (B.erase t) σ) :
    Injective (grow σ B t) := by
  intro d d' he
  have hu : (d t).2 rfl = (d' t).2 rfl := by
    apply Subtype.ext
    rw [← grow_t h, ← grow_t h, he]
  rw [grow, grow, hu] at he
  have hd := congrArg (post · ((d' t).2 rfl)) he
  rw [post_post, post_post] at hd
  funext s
  refine Prod.ext (congrFun (h.inj hd) s) (funext fun ht => ?_)
  subst s; exact hu

lemma grow_surj (h : Good v (B.erase t) σ) (ht : t ∈ B)
    {p : Hom L L} (hp : Supp B p) :
    ∃ d, grow σ B t d = p := by
  let u : Dest B t := ⟨p.e t, hp.mem_iff.mpr ht, p.tag_map t⟩
  have hu : Supp (B.erase t) (post p u) := by
    intro s hs
    by_cases hst : s = t
    · subst s; rw [post_e]; exact Equiv.swap_apply_right t (p.e t)
    exact hp.post ht u s (fun hb => hs (Finset.mem_erase.mpr ⟨hst,hb⟩))
  obtain ⟨d,hd⟩ := h.surj _ hu
  refine ⟨fun s => (d s, fun _ => u), ?_⟩
  change post (σ d) u = p
  rw [hd, post_post]

lemma post_dist {p : Hom L L} (hp : Supp B p) (ht : t ∈ B)
    (hm : ∀ s ∈ B, v s ≤ v t) (u u' : Dest B t) :
    ∃ S : Finset L.idx, S.card ≤ 3 ∧ (∀ s ∈ S, v s ≤ v t) ∧
      (∀ s ∉ S, (post p u).e s = (post p u').e s) := by
  let W : Finset L.idx := {t,u.1,u'.1}
  refine ⟨W.image p.e.symm, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le ..).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_insert_le ..).trans (by simp)
  · rintro s hs
    apply hm
    rw [← hp.mem_iff]
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
    rw [Equiv.apply_symm_apply]
    simp [W] at hw
    rcases hw with rfl|rfl|rfl
    · exact ht
    · exact u.2.1
    · exact u'.2.1
  · intro s hs
    have : p.e s ∉ W := fun h =>
      hs (Finset.mem_image.mpr ⟨_, h, Equiv.symm_apply_apply ..⟩)
    simp [W] at this
    rw [post_e, post_e, Equiv.swap_apply_of_ne_of_ne this.1 this.2.1,
      Equiv.swap_apply_of_ne_of_ne this.1 this.2.2]

lemma grow_good (h : Good v (B.erase t) σ) (ht : t ∈ B)
    (hm : ∀ s ∈ B, v s ≤ v t) : Good v B (grow σ B t) where
  fin s := by
    have := h.fin
    let := Fintype.ofFinite (D s)
    unfold Larger
    infer_instance
  sub s hs := by
    have he := h.sub s (fun hm => hs (Finset.mem_of_mem_erase hm))
    refine ⟨fun _ _ => Prod.ext (Subsingleton.elim ..) (funext fun hst => ?_)⟩
    subst s; contradiction
  supp _ := (h.supp _).erase.post ht _
  surj _ := grow_surj h ht
  inj := grow_inj h
  smooth := by
    intro t' d d' eq
    unfold grow
    by_cases htt : t = t'
    · subst t'
      have he : (fun s => (d s).1) = (fun s => (d' s).1) := by
        funext s
        by_cases hs : s = t
        · subst s; exact (h.sub t (Finset.notMem_erase _ _)).allEq _ _
        · rw [eq s hs]
      rw [he]
      exact post_dist (h.supp _).erase ht hm _ _
    obtain ⟨S,h3,hv,hout⟩ :=
      h.smooth t' (fun s => (d s).1) (fun s => (d' s).1)
        (fun s hs => by rw [eq s hs])
    refine ⟨S,h3,hv,fun s hs => ?_⟩
    rw [post_e, post_e, eq t htt, hout s hs]

lemma aux (v : L.idx → ℝ) (B : Finset L.idx) :
    ∃ (D : L.idx → Type) (σ : (∀ s, D s) → Hom L L), Good v B σ := by
  refine Finset.strongInductionOn B ?_
  intro S ih
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine ⟨fun _ => Unit, fun _ => Hom.refl L, {
      fin := fun _ => inferInstance
      sub := fun _ _ => inferInstance
      supp := fun _ _ _ => rfl
      surj := fun p hp =>
        ⟨fun _ => (), Hom.ext _ _ fun s => (hp s (Finset.notMem_empty _)).symm⟩
      inj := fun _ _ _ => Subsingleton.elim _ _
      smooth := fun _ _ _ _ => ⟨∅, by simp, by simp, fun _ _ => rfl⟩
    }⟩
  obtain ⟨t,ht,hm⟩ := S.exists_max_image v hS
  obtain ⟨D,σ,h⟩ := ih _ (Finset.erase_ssubset ht)
  exact ⟨_,_,grow_good h ht hm⟩

public theorem code (v : L.idx → ℝ) :
    ∃ (D : L.idx → Type) (σ : (∀ s, D s) ≃ Hom L L),
      (∀ s, Finite (D s)) ∧ (∀ s, Nonempty (D s)) ∧ Smooth v σ := by
  obtain ⟨D,f,h⟩ := aux v Finset.univ
  let σ := Equiv.ofBijective f ⟨h.inj, fun p => h.surj p (fun s hs =>
    (hs (Finset.mem_univ s)).elim)⟩
  exact ⟨D,σ,h.fin,fun s => ⟨σ.symm (Hom.refl L) s⟩,h.smooth⟩

end OAI.NumberTheory.BSD.RADCOM.Stamp.Digit
