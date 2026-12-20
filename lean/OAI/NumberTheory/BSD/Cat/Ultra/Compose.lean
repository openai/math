module
public import OAI.NumberTheory.BSD.Cat.Ultra.Bind
public import OAI.NumberTheory.BSD.Cat.Ultra.Single
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal

/-!
# Pre- and postcomposition

Special cases of `Transport.bind`.

* `P.pre ρ L`: reindex input, then apply `L`, then `P`.
  Square from composite to `P`: `P.preSquare`.
* `P.post F`: apply `P` then `F`. Square from `P` to composite: `P.postSquare`.

Definitional equalities on admission, objects, maps.
Composable links combine to `preLink`, `Link.post`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

section Pre

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {E : Stage}
variable (P : Transport D E) (ρ : κ → ι) (L : ∀ j, AddFun (C (ρ j)) (D j))

@[implicit_reducible]
def preDomain : P.BindDomain (C := C) (fun j _ => ρ j) (fun j => (L j).transport) where
  adm X := P.adm (fun j => (L j).obj (X (ρ j)))
  adm_iff _ := ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩

abbrev pre : Transport C E := (P.preDomain ρ L).bind

def preSquare : Square ρ L (.id E) (P.pre ρ L) P where
  adm h := h
  app _ := .refl _
  naturality _ _ _ := rfl

variable {X X' : ∀ i, (C i).Obj} {Y Y' : ∀ j, (D j).Obj}
variable {x y z : E.Obj}

def preLink (l : ∀ j, (L j).Link (X (ρ j)) (Y j)) (b : P.Link Y y) :
    (P.pre ρ L).Link X y :=
  (P.preDomain ρ L).composes.link (fun j => (l j).transport) b

variable {P ρ L}
variable {l : ∀ j, (L j).Link (X (ρ j)) (Y j)}
variable {r : (AddFun.id E).Link x y} {b : P.Link Y y}
variable {l' : ∀ j, (L j).Link (X' (ρ j)) (Y' j)} {b' : P.Link Y' z}

theorem preSquare_compat_iff {t : (P.pre ρ L).Link X x} :
    (P.preSquare ρ L).Compat l r t b ↔
      t.relHom (P.preLink ρ L l b) (fun i => (X i).id) r.iso.hom := by
  rw [Link.relHom_iff, Transport.map_id]
  exact ⟨fun h => h.comm, fun h => ⟨h⟩⟩

theorem preLink_relHom {f : ∀ i, X i ⟶ₒ X' i} {g : ∀ j, Y j ⟶ₒ Y' j} {a : y ⟶ₒ z}
    (hl : ∀ j, (l j).relHom (l' j) (f (ρ j)) (g j)) (hb : b.relHom b' g a) :
    (P.preLink ρ L l b).relHom (P.preLink ρ L l' b') f a :=
  (P.preDomain ρ L).composes.relHom (fun j => hl j) hb

theorem preLink_relCut [P.Exact] [∀ j, (L j).Exact]
    {U : ∀ i, (X i).Cut} {V : ∀ j, (Y j).Cut} {v : y.Cut}
    (hl : ∀ j, (l j).relCut (U (ρ j)) (V j)) (hb : b.relCut V v) :
    (P.preLink ρ L l b).relCut U v :=
  (P.preDomain ρ L).composes.relCut (fun j => hl j) hb

variable (P ρ L l b l' b')

theorem preLink_compat :
    (P.preSquare ρ L).Compat l (.id y) (P.preLink (X := X) ρ L l b) b :=
  preSquare_compat_iff.mpr (Link.rel_id _)

section
variable {P ρ L}

/-- Syntactic repackaging: forgetting precomposition. -/
def Link.unpre (t : (P.pre ρ L).Link X x) : P.Link (fun j => (L j).obj (X (ρ j))) x :=
  ⟨t.adm, t.iso⟩

theorem Link.unpre_compat (t : (P.pre ρ L).Link X x) :
    (P.preSquare ρ L).Compat (fun j => (L j).root (X (ρ j))) (.id x) t t.unpre := by
  constructor
  change t.iso.hom ∘ₒ P.map t.unpre.adm t.unpre.adm (fun j => ((L j).obj (X (ρ j))).id)
    = t.iso.hom
  rw [P.map_id, Hom.comp_id]

end

variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ j, (L j).Monoidal]

theorem preLink_unit :
    P.preLink ρ L (fun j => (L j).unitLink) P.unitLink =
      (P.pre ρ L).unitLink :=
  (P.preDomain ρ L).isMonoidal.link_unit

theorem preLink_tens :
    P.preLink ρ L (fun j => (l j).tens (l' j)) (b.tens b') =
      (P.preLink (X := X) ρ L l b).tens (P.preLink (X := X') ρ L l' b') :=
  (P.preDomain ρ L).isMonoidal.link_tens (fun j => (l j).transport) b
    (fun j => (l' j).transport) b'

theorem preSquare_isMonoidal : (P.preSquare ρ L).IsMonoidal where
  unit := preSquare_compat_iff.mpr (by rw [preLink_unit]; exact Link.rel_id _)
  tens h h' := by
    rw [preSquare_compat_iff] at h h' ⊢
    rw [preLink_tens]
    exact (h.tens h').congr fun i => id_tens_id _ _

end Pre

open Filter in
theorem Limit.pre {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {E : Stage}
    {P : Transport D E} {u : Ultrafilter κ} (h : P.Limit u)
    (ρ : κ → ι) (L : ∀ j, AddFun (C (ρ j)) (D j)) [∀ j, (L j).Vol] :
    (P.pre ρ L).Limit (u.map ρ) where
  scale_pos _ := zero_lt_one
  tendsto_vol l := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    simpa only [Function.comp_def, Pi.one_apply, AddFun.vol_obj] using h.tendsto_vol l.unpre

open Filter in
theorem Ultra.adm_pre {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {E : Stage}
    {P : Transport D E} [P.Exact] {u : Ultrafilter κ} (h : P.Ultra u)
    (ρ : κ → ι) (L : ∀ j, AddFun (C (ρ j)) (D j)) [∀ j, (L j).Vol]
    {X : ∀ i, (C i).Obj}
    (hx : ∃ r : ℝ, ∀ᶠ i in (u.map ρ : Filter ι), (X i).vol ≤ r) :
    (P.pre ρ L).adm X := by
  apply h.adm
  simpa only [Pi.one_apply, one_mul, AddFun.vol_obj, Ultrafilter.coe_map, eventually_map] using hx

section Post

variable {ι : Type*} {C : ι → Stage} {D E : Stage}
variable (P : Transport C D) (F : AddFun D E)

@[implicit_reducible]
def postDomain : F.transport.BindDomain (fun _ i => i) (fun _ => P) where
  adm := P.adm
  adm_iff _ := ⟨fun h => ⟨fun _ => h, trivial⟩, fun ⟨h, _⟩ => h ()⟩

abbrev post : Transport C E := (P.postDomain F).bind

def postSquare : Square (fun i => i) (fun i => .id (C i)) F P (P.post F) where
  adm h := h
  app _ := .refl _
  naturality _ _ _ := rfl

variable {P F}
variable {X X' Y : ∀ i, (C i).Obj} {x x' : D.Obj} {y y' : E.Obj}
variable {l : ∀ i, (AddFun.id (C i)).Link (X i) (Y i)} {r : F.Link x y}
variable {t : P.Link X x} {b : (P.post F).Link Y y}

def Link.post (t : P.Link X x) (r : F.Link x y) : (P.post F).Link X y :=
  (P.postDomain F).composes.link (fun _ => t) r.transport

theorem postSquare_compat_iff :
    (P.postSquare F).Compat l r t b ↔
      (t.post r).relHom b (fun i => (l i).iso.hom) y.id := by
  rw [Link.relHom_iff]
  exact ⟨fun h => h.comm, fun h => ⟨h⟩⟩

namespace Link

variable {t' : P.Link X' x'} {r' : F.Link x' y'}

theorem relHom.post {f : ∀ i, X i ⟶ₒ X' i} {a : x ⟶ₒ x'} {g : y ⟶ₒ y'}
    (h : t.relHom t' f a) (k : r.relHom r' a g) :
    (t.post r).relHom (t'.post r') f g :=
  (P.postDomain F).composes.relHom (g := fun _ => a) (fun _ => h) k

theorem relIso.post {f : ∀ i, X i ≅ₒ X' i} {a : x ≅ₒ x'} {g : y ≅ₒ y'}
    (h : t.relIso t' f a) (k : r.relIso r' a g) :
    (t.post r).relIso (t'.post r') f g :=
  h.hom.post k.hom

theorem relCut.post [P.Exact] [F.Exact] {U : ∀ i, (X i).Cut} {u : x.Cut} {v : y.Cut}
    (h : t.relCut U u) (k : r.relCut u v) :
    (t.post r).relCut U v :=
  (P.postDomain F).composes.relCut (V := fun _ => u) (fun _ => h) k

theorem post_compat (t : P.Link X x) (r : F.Link x y) :
    (P.postSquare F).Compat (fun i => .id (X i)) r t (t.post r) :=
  postSquare_compat_iff.mpr (t.post r).rel_id

/-- Post-link factorization. -/
def factorPost (s : (P.post F).Link X y) (t : P.Link X x) : F.Link x y :=
  ((P.postDomain F).complete.factor s (fun _ => t)).desingle

@[simp] theorem post_factorPost (s : (P.post F).Link X y) (t : P.Link X x) :
    t.post (s.factorPost t) = s :=
  (P.postDomain F).complete.link_factor s _

@[simp] theorem factorPost_post (t : P.Link X x) (r : F.Link x y) :
    (t.post r).factorPost t = r :=
  congrArg desingle ((P.postDomain F).complete.factor_link (fun _ => t) r.transport)

end Link

section

variable (P F)
variable [∀ i, (C i).Tensor] [D.Tensor] [E.Tensor] [P.Monoidal] [F.Monoidal]

theorem post_unit : P.unitLink.post F.unitLink = (P.post F).unitLink :=
  (P.postDomain F).isMonoidal.link_unit

variable {P F}

theorem Link.post_tens (t : P.Link X x) (r : F.Link x y) (t' : P.Link X' x') (r' : F.Link x' y') :
    (t.tens t').post (r.tens r') = (t.post r).tens (t'.post r') :=
  (P.postDomain F).isMonoidal.link_tens (fun _ => t) r.transport (fun _ => t') r'.transport

variable (P F)

theorem postSquare_isMonoidal : (P.postSquare F).IsMonoidal where
  unit := postSquare_compat_iff.mpr (by rw [post_unit]; exact Link.rel_id _)
  tens h h' := by
    rw [postSquare_compat_iff] at h h' ⊢
    rw [Link.post_tens, ← id_tens_id]
    exact h.tens h'

end

theorem Limit.post {u : Ultrafilter ι} {s : ι → ℝ} (h : P.Limit u s)
    (F : AddFun D E) [F.Vol] : (P.post F).Limit u s where
  scale_pos := h.scale_pos
  tendsto_vol l := by
    let t := P.root l.adm
    rw [(l.factorPost t).vol]
    exact h.tendsto_vol t

variable {S : Stage} {G : AddFun S D} {H : ∀ i, AddFun S (C i)}
variable (A : P.Accompanies G H)

namespace Accompanies

def post (F : AddFun D E) : (P.post F).Accompanies (F.comp G) H where
  app X := (A.app X).post (F.root (G.obj X))
  rel_map f := (A.rel_map f).post (F.root_rel_map (G.map f))

variable {A}

theorem Compat.post {W : S.Obj} {m : ∀ i, (H i).Link W (X i)} {v : G.Link W x}
    (h : A.Compat m v t) (r : F.Link x y) :
    (A.post F).Compat m (r.comp v) (t.post r) := by
  have hr : (F.root (G.obj W)).relIso r v.iso (r.comp v).iso :=
    (AddFun.Link.relHom_iff ..).mpr rfl
  exact h.rel.post hr

variable [∀ i, (C i).Tensor] [D.Tensor] [E.Tensor] [S.Tensor]
variable [P.Monoidal] [G.Monoidal] [∀ i, (H i).Monoidal]

theorem IsMonoidal.post (h : A.IsMonoidal) (F : AddFun D E) [F.Monoidal] :
    (A.post F).IsMonoidal where
  rel_unit := by
    rw [← post_unit]
    exact h.unit.post F.unitLink
  rel_tens V W := by
    have g : (F.root (G.obj (V ⊗ₒ W))).relIso
        ((F.root (G.obj V)).tens (F.root (G.obj W)))
        (G.tensIso V W) ((F.comp G).tensIso V W) := by
      apply (AddFun.Link.relHom_iff ..).mpr
      rw [AddFun.Link.tens_iso_hom, AddFun.root_iso, AddFun.root_iso,
        Iso.refl_hom, Iso.refl_hom, id_tens_id]
      rfl
    dsimp only [Accompanies.post]
    rw [← Link.post_tens]
    exact (h.rel_tens V W).post g

end Accompanies

end Post

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
