module

public import OAI.NumberTheory.Langlands.DG.Restrict
public import OAI.NumberTheory.Langlands.DG.Weak

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Small strongly pretriangulated full subcategories.
-/

universe u

open CategoryTheory

theorem Chain.quasiIso_id (A : Ch) : (Chain.id A).QuasiIso := by
  intro n
  have : (Chain.id A).homology n = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    rfl
  rw [this]
  exact Function.bijective_id

namespace DGCat
variable (D : DGCat.{u})

theorem reindex_qff {I : Type*} (X : I → D.Obj) : (D.reindexι X).QFF :=
  fun _ _ => Chain.quasiIso_id _

variable [Stable D]

theorem stable_reindex {I : Type*} (X : I → D.Obj)
    (zero : ∃ i, D.id (X i) = 0)
    (shift : ∀ i n, ∃ j, X j = (D.shift (X i) n).obj)
    (cone : ∀ i j (f : D.Z (X i) (X j)), ∃ k, X k = (D.cone f).obj) :
    Stable (D.reindex X) where
  zero := zero
  shift i n := by
    obtain ⟨j,s,e⟩ : ∃ (j : I) (s : D.Shift (X i) n), X j = s.obj :=
      (shift i n).imp fun _ e => ⟨_,e⟩
    obtain ⟨_,a,b,c,d,e',f,g⟩ := s
    cases e
    exact ⟨⟨j,a,b,c,d,e',f,g⟩⟩

  cone {i j} f := by
    obtain ⟨k,s,e⟩ : ∃ (k : I) (s : @Cone D (X i) (X j) f), X k = s.obj :=
      (cone i j f).imp fun _ e => ⟨_,e⟩
    obtain ⟨_,a,b,c,d,e',g,h,l,m,n,o,p,q⟩ := s
    cases e
    exact ⟨⟨k,a,b,c,d,e',g,h,l,m,n,o,p,q⟩⟩

namespace Close

structure Stage where
  I : Type
  obj : I → D.Obj

variable {D}

inductive Term (s : Stage D)
  | prev (i : s.I)
  | shift (i : s.I) (n : ℤ)
  | cone (i j : s.I) (f : D.Z (s.obj i) (s.obj j))

def next (s : Stage D) : Stage D where
  I := Term s
  obj
    | .prev i => s.obj i
    | .shift i n => (D.shift (s.obj i) n).obj
    | .cone _ _ f => (D.cone f).obj

def tower (s : Stage D) : ℕ → Stage D
  | 0 => s
  | n+1 => next (tower s n)

def all (s : Stage D) : Stage D where
  I := Σ n, (tower s n).I
  obj i := (tower s i.1).obj i.2

theorem up (s : Stage D) {n m : ℕ} (h : n ≤ m) (i : (tower s n).I) :
    ∃ j, (tower s m).obj j = (tower s n).obj i := by
  induction h with
  | refl => exact ⟨i,rfl⟩
  | step _ ih =>
    obtain ⟨j,e⟩ := ih
    exact ⟨Term.prev j, e⟩

theorem stable_all (s : Stage D) (h : ∃ i, D.id (s.obj i) = 0) :
    Stable (D.reindex (all s).obj) := by
  apply stable_reindex
  · obtain ⟨i,e⟩ := h
    exact ⟨⟨0,i⟩,e⟩
  · rintro ⟨m,i⟩ n
    exact ⟨⟨m+1, Term.shift i n⟩, rfl⟩
  · rintro ⟨m,i⟩ ⟨n,j⟩
    obtain ⟨x,e⟩ := up s (le_max_left m n) i
    obtain ⟨y,f⟩ := up s (le_max_right m n) j
    change ∀ (g : D.Z ((tower s m).obj i) ((tower s n).obj j)),
      ∃ k, (all s).obj k = (D.cone g).obj
    rw [← e, ← f]
    exact fun g => ⟨⟨max m n + 1, Term.cone x y g⟩, rfl⟩

end Close

/-- Close a small collection of objects under zero, shifts, cones. -/
theorem exists_small {I : Type} (X : I → D.Obj) :
    ∃ (J : Type) (Y : J → D.Obj), Stable (D.reindex Y) ∧ ∀ i, ∃ j, Y j = X i := by
  obtain ⟨z,e⟩ := Stable.zero (C := D)
  let s : Close.Stage D := ⟨Option I, fun i => i.elim z X⟩
  exact ⟨_, _, Close.stable_all s ⟨none,e⟩, fun i => ⟨⟨0,some i⟩, rfl⟩⟩

end DGCat

namespace Diag
open Shape
variable {K : Shape} {D : DGCat.{u}}

theorem factor_reindex {I : Type*} (X : I → D.Obj) (f : Diag K D)
    (h : ∀ i, ∃ j, X j = f.ob i) :
    ∃ g, ((D.reindexι X).post K).obj g = f := by
  choose j e using h
  have : ∃ g, ((D.reindexι (X ∘ j)).post K).obj g = f := by
    rw [show X ∘ j = f.ob from funext e]
    exact ⟨shrink f,ext rfl (fun a => heq_of_eq ((D.reindexι _).post_on _ a))⟩
  obtain ⟨g,d⟩ := this
  let F : Strict (D.reindex (X ∘ j)) (D.reindex X) := (D.reindex X).reindexι j
  have m : D.reindexι (X ∘ j) = (D.reindexι X).comp F := rfl
  rw [m,Strict.comp_post,Strict.comp_obj] at d
  exact ⟨_,d⟩

variable [Stable D]

theorem factor_small (f : Diag K D) :
    ∃ (C : DGCat.{0}) (ι : Strict C D) (f' : Diag K C),
        Stable C ∧ ι.QFF ∧ (ι.post K).obj f' = f := by
  obtain ⟨_,Y,s,h⟩ := D.exists_small f.ob
  obtain ⟨f',e⟩ := factor_reindex Y f h
  exact ⟨_,_,_,s,D.reindex_qff _,e⟩

theorem factor_small_two {L : Shape} (f : Diag K D) (g : Diag L D) :
    ∃ (C : DGCat.{0}) (ι : Strict C D) (f' : Diag K C) (g' : Diag L C),
        Stable C ∧ ι.QFF ∧ (ι.post K).obj f' = f ∧ (ι.post L).obj g' = g := by
  obtain ⟨_,Y,s,h⟩ := D.exists_small (Sum.elim f.ob g.ob)
  obtain ⟨f',e⟩ := factor_reindex Y f fun i => h (.inl i)
  obtain ⟨g',d⟩ := factor_reindex Y g fun i => h (.inr i)
  exact ⟨_,_,_,_,s,D.reindex_qff _,e,d⟩

end Diag
end OAI.NumberTheory.Langlands.DG
