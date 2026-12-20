module

public import OAI.NumberTheory.BSD.C10.Stage.PPower

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open Function

namespace PConfig

variable {p q r : PConfig}

theorem Emb.factor (f : p.Emb r) (g : q.Emb r)
    (ha : ∀ i, f.anc i ∈ Set.range g.anc)
    (hb : ∀ i, f.hom.aux.emb i ∈ Set.range g.hom.aux.emb) :
    ∃ h : p.Emb q, h.trans g = f := by
  obtain ⟨h,hh⟩ := f.hom.factor g.hom hb
    (fun i => False.elim (p.pure.false i)) ha
  have hs : (h.trans g.hom).Separated := hh.symm ▸ f.sep
  exact ⟨⟨h, hs.of_trans⟩, Emb.ext hh⟩

/-- A small code for permanent configurations up to relabeling. -/
structure Piece : Type where
  n : ℕ
  m : ℕ
  grp : Fin m → AuxGroup
  supp : ∀ i, (grp i).supp ↪ Fin n
  good : (Config.ofAux palette (.of (Fin n)) ⟨.of (Fin m), grp⟩ supp).precision.PD

@[implicit_reducible]
def Piece.decode (c : Piece) : PConfig where
  cfg := Config.ofAux palette (.of (Fin c.n)) ⟨.of (Fin c.m), c.grp⟩ c.supp
  pure := ⟨Empty.elim⟩
  good := c.good

private theorem pick {α : Type} [Finite α] (P : α → Prop) :
    ∃ (n : ℕ) (a : Fin n ↪ α), ∀ x, x ∈ Set.range a ↔ P x := by
  let := Fintype.ofFinite {x // P x}
  let e := (Fintype.equivFin {x // P x}).symm
  exact ⟨_, e.toEmbedding.trans (.subtype P), fun x =>
    ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
      fun h => ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)⟩⟩⟩

/-- Cut out a set of anchors and groups closed under supports in both
directions. -/
theorem exists_piece (p : PConfig)
    (A : p.A → Prop) (G : p.cfg.aux.ix → Prop)
    (closed : ∀ i k, A (p.cfg.auxEmb i k) ↔ G i) :
    ∃ (c : Piece) (f : c.decode.Emb p),
      (∀ x, x ∈ Set.range f.anc ↔ A x) ∧
      (∀ i, i ∈ Set.range f.hom.aux.emb ↔ G i) := by
  obtain ⟨n,a,ha⟩ := pick A
  obtain ⟨m,g,hg⟩ := pick G
  have hex (i : Fin m) :=
    factorEmb (p.cfg.auxEmb (g i)) a
      (fun k => (ha _).mpr ((closed _ k).mpr ((hg _).mp ⟨i,rfl⟩)))
  choose s hs using hex
  let q := Config.ofAux palette (.of (Fin n))
    ⟨.of (Fin m), fun i => p.cfg.aux.g (g i)⟩ s
  let f : q.Hom p.cfg := {
    anc := a
    aux := ⟨g, fun _ => rfl⟩
    ord := ⟨⟨Empty.elim, fun i => Empty.elim i⟩, fun i => Empty.elim i⟩
    auxEmb := fun i => heq_of_eq (hs i).symm
    ordEmb := fun i => Empty.elim i
  }
  have sep : f.Separated := {
    aux := fun i j k h => (hg i).mpr ((closed i k).mp ((ha _).mp ⟨j,h.symm⟩))
    ord := fun i => False.elim (p.pure.false i)
  }
  exact ⟨⟨_,_,_,_,sep.precision_PD p.good⟩, ⟨f,sep⟩, ha, hg⟩

private theorem part {α β γ : Type} {a : α ↪ γ} {b : β ↪ γ}
    (h : ∀ x, x ∈ Set.range b ↔ x ∉ Set.range a) :
    Partition a b where
  disjoint i j hij := ((h _).mp ⟨j,rfl⟩) ⟨i,hij⟩
  cover x := (em (x ∈ Set.range a)).imp_right (h x).mpr

/-- Complement of an embedding, in coded form. -/
theorem Emb.complement (f : p.Emb q) :
    ∃ (c : Piece) (b : Block p.cfg q.cfg c.decode.cfg), b.toHom = f.hom := by
  have hc (i k) :
      q.cfg.auxEmb i k ∈ Set.range f.anc ↔ i ∈ Set.range f.hom.aux.emb := by
    constructor
    · rintro ⟨j,hj⟩
      exact f.sep.aux i j k hj.symm
    · rintro ⟨x,rfl⟩
      exact ⟨_, (f.hom.aux_apply x k).symm⟩
  obtain ⟨c,g,ha,hg⟩ := q.exists_piece
    (· ∉ Set.range f.anc) (· ∉ Set.range f.hom.aux.emb)
    (fun i k => not_congr (hc i k))
  exact ⟨c, {
    toHom := f.hom
    rest := g.hom
    auxPartition := part hg
    ordPartition := part (fun i => False.elim (q.pure.false i))
    ancPartition := part ha
  }, rfl⟩

end PConfig

private theorem decompLabels {I : Type} {A : I → Type} {B : Type}
    {f : ∀ i, A i ↪ B} {label : B → I}
    (h : ∀ i x, x ∈ Set.range (f i) ↔ label x = i) :
    Decomp f where
  apart := fun i j x y e =>
    ((h i _).mp ⟨x,e⟩).symm.trans ((h j _).mp ⟨y,rfl⟩)
  cover x := ⟨label x, (h _ _).mpr rfl⟩

namespace PConfig

/-- Partition along labels on anchors and groups. -/
theorem exists_parts (p : PConfig) {I : Type}
    (a : p.A → I) (b : p.cfg.aux.ix → I)
    (closed : ∀ i k, a (p.cfg.auxEmb i k) = b i) :
    ∃ (q : I → PConfig) (f : ∀ i, (q i).Emb p),
      Cover f ∧
      (∀ i x, x ∈ Set.range (f i).anc ↔ a x = i) ∧
      (∀ i x, x ∈ Set.range (f i).hom.aux.emb ↔ b x = i) := by
  choose c f ha hb using fun i => p.exists_piece
    (fun x => a x = i) (fun x => b x = i) (fun _ _ => by rw [closed])
  exact ⟨fun i => (c i).decode, f, {
    anc := decompLabels ha
    aux := decompLabels hb
    ord := decompLabels (label := fun x => False.elim (p.pure.false x))
      (fun _ x => False.elim (p.pure.false x))
  }, ha, hb⟩

end PConfig
end OAI.NumberTheory.BSD.C10
