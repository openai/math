module

public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Generate
import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Pulling a spawned system along a full, essentially surjective functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac

open WireSys

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D] {F : TFun C D} {A S : WireSys D}
  {X Y : C} {M N : D} {J : Type*} {ax : J → A.Emb S}

namespace PullGen

structure Rich (F : TFun C D) : Prop where
  full (X Y : C) : Function.Surjective (F.map : Mor X Y → _)
  ess (Y : D) : ∃ X, Nonempty (IsoA (F X) Y)

variable (h : Rich F) (V : (S.pull F).Sub)

include h in
lemma lift (i : IsoA M (F X)) (j : IsoA N (F Y)) (f : Mor M N) :
    ∃ g : Mor X Y, f ≫ₐ j.hom = i.hom ≫ₐ F.map g := by
  obtain ⟨g, eq⟩ := h.full X Y (i.inv ≫ₐ f ≫ₐ j.hom)
  exact ⟨g, by simp [eq]⟩

def Member (p : S.pred M) : Prop :=
  ∀ X (i : IsoA M (F X)), V.mem (S.map i.hom p)

include h in
lemma member (p : S.pred M) (i : IsoA M (F X))
    (hp : V.mem (S.map i.hom p)) : Member V p := by
  intro Y j
  obtain ⟨g, eq⟩ := lift h i j (aid _)
  rw [Mor.aid_seq] at eq
  rw [eq, S.map_seq]
  exact V.map g hp

def duo (i : IsoA M (F X)) (j : IsoA N (F Y)) : IsoA (M ⊗ₒ N) (F (X ⊗ₒ Y)) :=
  (i.tensor j).trans (F.mul X Y)

lemma duo_cyl (i : IsoA M (F X)) (j : IsoA N (F Y)) (p : S.pred M) :
    S.map (duo i j).hom (S.ten.cyl N p) =
      (S.pull F).ten.cyl Y (S.map i.hom p) := by
  change S.map (i.hom ⊗ₐ j.hom ≫ₐ _) _ = _
  rw [S.map_seq, S.ten.map_cyl]
  rfl

def divided (h : Rich F) (V : (S.pull F).Sub) : S.Sub where
  mem := Member V
  top _ _ := by rw [S.map_hom_top]; exact V.top
  bot _ _ := by rw [S.map_bot]; exact V.bot
  sup p q X i := by rw [S.map_sup]; exact V.sup (p X i) (q X i)
  inf p q X i := by rw [S.map_hom_inf]; exact V.inf (p X i) (q X i)
  map {M N} f _ p _ j := by
    obtain ⟨X, ⟨i⟩⟩ := h.ess M
    obtain ⟨g, eq⟩ := lift h i.symm j f
    rw [S.map_hom_map _ _ eq]
    exact V.map g (p X i.symm)
  pre {M N} f _ p _ i := by
    obtain ⟨Y, ⟨j⟩⟩ := h.ess N
    obtain ⟨g, eq⟩ := lift h i j.symm f
    rw [S.map_hom_pre _ _ eq]
    exact V.pre g (p Y j.symm)

  cyl N M _ p := by
    obtain ⟨X, ⟨i⟩⟩ := h.ess M
    obtain ⟨Y, ⟨j⟩⟩ := h.ess N
    apply member h V _ (duo i.symm j.symm)
    rw [duo_cyl]
    exact V.cyl Y (p X i.symm)

lemma divided_closed (c : V.AttainClosed) : (divided h V).AttainClosed := by
  intro M p hp X i
  apply c
  intro ε e
  obtain ⟨N, q, m, v, d⟩ := hp ε e
  obtain ⟨Y, ⟨j⟩⟩ := h.ess N
  rw [← S.mass_iso j, ← S.mass_pull] at m d
  refine ⟨Y, S.map (duo i j.symm).hom q, m, v _ _, ?_⟩
  rw [← duo_cyl i j.symm]
  exact (S.dist_map_hom _ _ _).trans_lt d

end PullGen

open PullGen

lemma Spawns.pull (s : Spawns ax) (h : Rich F) :
    Spawns (fun j => (ax j).pull F) := by
  intro V c v X p
  have all := s (divided h V) (divided_closed h V c) (by
    intro j M q Y i
    rw [← (ax j).app_map]
    exact v j _) (X := F X) p
  have a : V.mem (S.map (aid (F X)) p) := all X (.refl _)
  rwa [S.map_aid] at a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
