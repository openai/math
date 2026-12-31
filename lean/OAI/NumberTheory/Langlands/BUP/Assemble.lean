module

public import OAI.NumberTheory.Langlands.BUP.UltraPre
public import OAI.NumberTheory.Langlands.DG.Diag.PiDiag

/-! # Literal assembly of diagrams and maps -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory DG

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} (K : BUP U C)
  {S : Shape}

abbrev look (i : I) : Strict (S ⤇ K.pre) (S ⤇ C i) := (K.eval i).post S

section
variable (d : ∀ i, Diag S (C i))
variable (h : ∀ s, K.Bulk (fun i => (d i).ob s))

def stage : Strict ((DGCat.pi C).reindex (Diag.pi d).ob) K.pre where
  obj s := ⟨_, h s⟩
  map := .id _
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Assemble a diagram in the prequotient. -/
def assemble : Diag S K.pre :=
  ((K.stage d h).post S).obj (Diag.shrink (Diag.pi d))

theorem assemble_ob (s) :
    (K.assemble d h).ob s = ⟨fun i => (d i).ob s, h s⟩ := rfl

theorem assemble_proj (i : I) : (K.look i).obj (K.assemble d h) = d i := by
  refine Eq.trans ?_ (Diag.proj_pi d i)
  refine Diag.ext rfl fun a => ?_
  unfold look assemble
  rw [Strict.post_on,Strict.post_on,Strict.post_on]
  rfl

end

variable {f g : Diag S K.pre}

set_option backward.isDefEq.respectTransparency.types false in
theorem homogeneous (a : ∀ i, (S ⤇ C i).hom ((K.look i).obj f) ((K.look i).obj g))
    {n} (h : ∀ i, Deg n (a i)) :
    ∃ x, Deg n x ∧ ∀ i, (@Strict.map _ _ (K.look i) f g) x = a i := by

  let t (s v) : S.edge s v →ₗ[ℚ] K.pre.hom (f.ob s) (g.ob v) :=
    Gr.family (fun i => Diag.eval (a i)) n (fun i => Diag.deg_eval (h i))
  have ht (s v) : OfDeg n (t s v) :=
    fun {_ _} h' => Gr.deg_pi_iff.mpr fun i => Diag.deg_eval (h i) h'
  refine ⟨Shape.mkCo (fun {_ _} => t _ _) n ht, ?_, fun i => Diag.hom_ext fun x => ?_⟩
  · exact Diag.deg_co_iff.mp (Shape.deg_co.mpr (fun {_ _} => ht _ _))
  · unfold look
    rw [Strict.eval_post]
    rfl

theorem cochain_ext {a b : (S ⤇ K.pre).hom f g}
    (h : ∀ i, (K.look i).map a = (K.look i).map b) : a = b := by
  unfold look at h
  refine Diag.hom_ext fun x => Gr.pi_ext fun i => ?_
  exact ((K.eval i).eval_post a x).symm.trans
    ((congrArg (Diag.eval · x) (h i)).trans ((K.eval i).eval_post b x))

theorem look_hom_ext {a b : f ⟶ g} (h : ∀ i, (K.look i).h.map a = (K.look i).h.map b) : a = b := by
  obtain ⟨x,rfl⟩ := (S ⤇ K.pre).π_surjective a
  obtain ⟨y,rfl⟩ := (S ⤇ K.pre).π_surjective b
  simp only [Strict.h_map_π] at h
  choose t dt ht using fun i => (S ⤇ C i).π_eq_iff.mp (h i)
  obtain ⟨u,d,hu⟩ := K.homogeneous t dt
  refine (S ⤇ K.pre).π_eq_iff.mpr ⟨u,d, K.cochain_ext fun i => ?_⟩
  rw [map_sub,← Chain.d,hu]
  exact ht i

theorem hom_exists (a : ∀ i, (K.look i).obj f ⟶ (K.look i).obj g) :
    ∃ u : f ⟶ g, ∀ i, (K.look i).h.map u = a i := by
  choose z hz using fun i => (S ⤇ C i).π_surjective (a i)
  obtain ⟨u,d,hu⟩ := K.homogeneous (fun i => (z i).1) (fun i => (z i).2.1)
  refine ⟨(S ⤇ K.pre).π ⟨u,d,K.cochain_ext fun i => ?_⟩, fun i => ?_⟩
  · rw [map_zero,← Chain.d,hu]
    exact (z i).2.2
  · rw [Strict.h_map_π]
    exact (congrArg _ (Subtype.ext (hu i))).trans (hz i)

theorem iso_exists (a : ∀ i, (K.look i).obj f ≅ (K.look i).obj g) :
    ∃ u : f ≅ g, ∀ i, (K.look i).h.map u.hom = (a i).hom := by
  obtain ⟨u,h⟩ := K.hom_exists (fun i => (a i).hom)
  obtain ⟨v,k⟩ := K.hom_exists (fun i => (a i).inv)
  exact ⟨⟨u,v, K.look_hom_ext (by simp [h,k]), K.look_hom_ext (by simp [h,k])⟩,h⟩

end OAI.NumberTheory.Langlands.BUP
