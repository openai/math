module
public import OAI.NumberTheory.EllipticRank.Inv.API.Reindex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems.Ctx
open Reindex
set_option synthInstance.maxSize 4096

variable {W : Type*} {α : W → Type}

/-- Take a subcontext (some of the symbol occurrences). -/
def Project (c d : Ctx α) (f : c.Ω → d.Ω) :=
  ∃ i : d.I ↪ c.I, (∀ j, d.slot j = c.slot (i j)) ∧
    ∀ x j, cell d j (f x) = cell c (i j) x

namespace Project
variable {c d e p : Ctx α}

theorem refl (c : Ctx α) : Project c c id :=
  ⟨.refl _,fun _ => rfl,fun _ _ => rfl⟩

theorem comp {f g} (k : Project d e g) (h : Project c d f) : Project c e (g ∘ f) :=
  let ⟨i,a,b⟩ := h; let ⟨j,a',b'⟩ := k
  ⟨j.trans i, fun l => (a' l).trans (a _), fun _ _ => (b' ..).trans (b ..)⟩

theorem fst (c d : Ctx α) : Project (c.prod d) c Prod.fst :=
  ⟨.inl,fun _ => rfl,fun _ _ => rfl⟩

theorem snd (c d : Ctx α) : Project (c.prod d) d Prod.snd :=
  ⟨.inr,fun _ => rfl,fun _ _ => rfl⟩

theorem proj {I : Type} [Fintype I] (c : I → Ctx α) (j) :
    Project (pi c) (c j) (fun x => x j) :=
  ⟨⟨fun i => ⟨j,i⟩, by intro _ _ h; exact eq_of_heq (Sigma.mk.inj h).2⟩,fun _ => rfl,fun _ _ => rfl⟩

theorem prod {f g} (h : Project c d f) (k : Project e p g) :
    Project (c.prod e) (d.prod p) (fun x => (f x.1,g x.2)) := by
  obtain ⟨i,a,b⟩ := h; obtain ⟨j,u,v⟩ := k
  exact ⟨i.sumMap j, by rintro (_|_); exact a _; exact u _,
    by rintro x (_|_); exact b _ _; exact v _ _⟩

theorem of_reindex (r : Reindex c d) : Project c d r.b :=
  ⟨r.a.symm.toEmbedding, r.symm.ha, by
    intro x j
    change _ = cell c (r.a.symm j) x
    rw [r.cell_eq,Equiv.apply_symm_apply]⟩

private theorem iso (i : d.I ≃ c.I) (a : ∀ j, d.slot j = c.slot (i j)) :
    ∃ r : Reindex c d, r.a.symm = i := by
  let g : ∀ j, α (d.slot j) ≃ α (c.slot (i j)) := fun j => .cast <| congrArg α (a j)
  let f := d.symbols.trans ((i.piCongr g).trans c.symbols.symm)
  refine ⟨Reindex.symm ⟨i,f,a,?_⟩,rfl⟩
  intro j x
  change g j (d.symbols x j) = c.symbols (f x) (i j)
  simp [f]

/-- Up to reindexing, product projection. -/
theorem split {f} (h : Project c d f) :
    ∃ e : Ctx α, ∃ r : Reindex c (d.prod e), ∀ x, f x = (r.b x).1 := by
  classical
  obtain ⟨i,a,b⟩ := h
  let e := ofFamily α (fun j : {j // j ∉ Set.range i} => c.slot j.1)
  let k : (d.prod e).I ≃ c.I :=
    (Equiv.sumCongr (Equiv.ofInjective _ i.injective) (.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range i))
  obtain ⟨r,w⟩ := iso k (by rintro (_|_); exact a _; rfl)
  refine ⟨e,r,fun x => d.symbols.injective (funext fun j => ?_)⟩
  have : cell d j (f x) = cell d j (r.b x).1 := by
    rw [b]
    change cell c (k (.inl j)) x = cell (d.prod e) (.inl j) (r.b x)
    rw [← w,r.cell_eq,Equiv.apply_symm_apply]
  exact eq_of_heq (Sigma.mk.inj this).2
