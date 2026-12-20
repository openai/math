module

public import OAI.NumberTheory.EllipticRank.ANG.Typed
public import OAI.NumberTheory.EllipticRank.ANG.Projection
public import OAI.NumberTheory.EllipticRank.LEX.Seat
public import OAI.NumberTheory.EllipticRank.LEX.RenameChart

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open LEX.Env Filter
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof

variable {k : Sector ι} {x : E.Ω → A}

lemma Typed.root {r : E.lex.Root} {g : r.Sym → A} (h : Hue E.a r.st k g) :
    Typed k (g ∘ r.sym) := by
  apply Typed.spot (E := E) (p := .root r) (f := g) _ h
  filter_upwards [(LEX.Env.Chart.sound_roots {r}).charts] with c m
  exact m (by simp)

lemma Hue.seat {d : Station E.C A} (s : E.lex.Seat d) {x : A → B}
    (h : Hue E.a d k x) : Typed k (x ∘ s.sym) :=
  Typed.root (E := E) (r := s.root) (g := x ∘ s.read)
    ((hue_iso E.a s.root.st d s.iso x).mpr h)

lemma Typed.perm (h : Typed k x) (π : E.lex.Perm) : Typed k (x ∘ π.act) := by
  refine ⟨(h.on_.perm π).mono (Set.subset_univ _), π.eventually_chart.mp ?_⟩
  filter_upwards [h.hue] with c h
  apply (hue_rename E.a c.ctx (π.chart c).ctx (π.rename c) _).mp
  have e : (((x ∘ π.act) ∘ (π.chart c).emb) ∘ (π.rename c).send) = x ∘ c.emb := by
    rw [Function.comp_assoc x, π.act_emb]
    simp [Function.comp_assoc]
  rwa [e]

lemma typed_perm (π : E.lex.Perm) : Typed k (x ∘ π.act) ↔ Typed k x :=
  ⟨fun h => by simpa [Function.comp_assoc] using h.perm π⁻¹, fun h => h.perm _⟩

lemma origin_perm (π : E.lex.Perm) (x : E.Ω → A) :
    origin (x ∘ π.act) = origin x := by
  simp [origin,typed_perm]

variable {m : ℕ} [NeZero m]

lemma Split.L_perm {f : Face ι} (s : Split k f) (x : E.Ω → ZMod m) (π : E.lex.Perm) :
    s.L x ∘ π.act = s.L (x ∘ π.act) := by
  unfold L pad
  rw [Function.comp_assoc, π.split]

lemma trim_perm (π : E.lex.Perm) (t : List (Face ι)) (k : Sector ι) (x : E.Ω → ZMod m) :
    trim t k x ∘ π.act = trim t k (x ∘ π.act) := by
  induction t generalizing k x with
  | nil => rw [trim,trim]
  | cons f t ih =>
    rw [trim,trim]
    cases slice k f with
    | all => exact ih ..
    | none => rfl
    | split s =>
      exact (ih ..).trans (congrArg (trim t s.l) (s.L_perm x π))

lemma proj_perm (k : Sector ι) (x : E.Ω → ZMod m) (π : E.lex.Perm) :
    proj k x ∘ π.act = proj k (x ∘ π.act) := by
  rw [proj,trim_perm,proj,origin_perm]

end OAI.NumberTheory.EllipticRank.ANG
