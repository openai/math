module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Tone

/-! # Action on a generated pulse ambient -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable {D : Desk} {G H : Coef}

/-- A pulse transport that ignores page and shape. -/
structure Shift (f : Pulse D.B G →+ Pulse D.B H) : Prop where
  page {c v} : v ∈ D.page c → f v ∈ D.page c
  div {p c s v} : v ∈ (D.div p).pulse G c s → f v ∈ (D.div p).pulse H c s

namespace Shift

variable {f : Pulse D.B G →+ Pulse D.B H} (h : Shift f)

/-- Shift on ambient folios. -/
def map : D.Folio G →+ D.Folio H :=
  (f.comp D.hall.subtype).codRestrict D.hall fun v => by
    obtain ⟨_,hc,hv⟩ := get_sheet v
    exact ⟨_,hc,h.page hv⟩

theorem tracks (S) : Tracks S h.map where
  initial _ hv := by
    obtain ⟨_,hv,g⟩ := hv
    exact ⟨_,h.page hv,g⟩
  final _ hv := by
    obtain ⟨_,hv,g⟩ := hv
    exact ⟨_,h.div hv,g⟩

end Shift

variable (D G) {V : Type} [AddCommGroup V]

/-- Concrete ambient: exactly the pulse elements fitting tight pages. -/
structure Reader (j : V →+ Pulse D.B G) : Prop where
  into (v) : ∃ c, D.Bound c ∧ j v ∈ D.page c
  back {v c} : D.Bound c → v ∈ D.page c → ∃ u, j u = v
  injective : Function.Injective j

namespace Reader

variable {D G} {j : V →+ Pulse D.B G} (r : Reader D G j)

/-- Embed V in the ambient space. -/
def read : V →+ D.Folio G :=
  j.codRestrict D.hall fun v => by
    obtain ⟨_,hc,hv⟩ := r.into v; exact ⟨_,hc.dry,hv⟩

theorem faithful : Function.Injective r.read :=
  fun _ _ e => r.injective (congrArg Subtype.val e)

def embed : V →+ D.Book G :=
  r.read.codRestrict D.tight (fun v => r.into v)

theorem bijective : Function.Bijective r.embed := by
  refine ⟨fun _ _ h => r.faithful (congrArg Subtype.val h), fun v => ?_⟩
  obtain ⟨_,hc,hv⟩ := v.prop
  obtain ⟨u,e⟩ := r.back hc hv
  exact ⟨u,Subtype.ext (Subtype.ext e)⟩

def equiv : V ≃+ D.Book G := AddEquiv.ofBijective _ r.bijective

variable {i : ℕ}

/-- Ring action on V. -/
def use (a : D.keyboard i) : AddMonoid.End V :=
  r.equiv.symm.toAddMonoidHom.comp ((a.val G).comp r.embed)

theorem embed_use (a : D.keyboard i) (v) :
    r.embed (r.use a v) = a.val G (r.embed v) :=
  r.equiv.apply_symm_apply _

theorem action {a : D.keyboard i} {A} (h : Plays a A) (v) :
    r.read (r.use a v) = A G (r.read v) := by
  change (r.embed _).val = _
  rw [r.embed_use]; exact h G (r.embed v)

theorem pay {a : D.keyboard i} {P} (h : paidAt a P)
    {c} (hc : D.Bound c) {v} (hv : j v ∈ D.page c) :
    j (r.use a v) ∈ D.page (c+D.fare i P) := by
  obtain ⟨A,h,k⟩ := h
  change r.read _ ∈ D.sheet _
  rw [r.action (show Plays a A from k)]
  exact h.tone hc hv

theorem comm [D.Cursor] [D.Mobile] {l : ℕ} (hne : i ≠ l)
    (a : D.keyboard i) (b : D.keyboard l) (v) :
    r.use a (r.use b v) = r.use b (r.use a v) := by
  obtain ⟨_,_,ma,ha⟩ := rep a
  obtain ⟨_,_,mb,hb⟩ := rep b
  obtain ⟨_,_,ax,fa⟩ := ma.foot
  obtain ⟨_,_,bx,fb⟩ := mb.foot
  apply r.faithful
  rw [r.action ha,r.action hb,r.action hb,r.action ha]
  exact fa.comm fb (Set.disjoint_left.mpr fun x hx hy =>
    hne ((ax x hx).symm.trans (bx x hy))) _ _

theorem transfer {W : Type} [AddCommGroup W] {k : W →+ Pulse D.B H}
    (s : Reader D H k) {f : Pulse D.B G →+ Pulse D.B H} (h : Shift f)
    (F : V → W) (fmap : ∀ v, k (F v) = f (j v))
    (a : D.keyboard i) (v) :
    s.use a (F v) = F (r.use a v) := by
  have eq (v) : s.read (F v) = h.map (r.read v) := Subtype.ext (fmap v)
  obtain ⟨_,_,m,ha⟩ := rep a
  obtain ⟨_,_,_,fa⟩ := m.foot
  apply s.faithful
  rw [s.action ha,eq,eq,r.action ha]
  exact fa (h.tracks _) _

variable [Module D.E.R V]

/-- Scalar compatibility. -/
def Over (j : V →+ Pulse D.B G) : Prop :=
  ∀ x : D.E.R, ∃ f : Pulse D.B G →+ Pulse D.B G, Shift f ∧ ∀ v, j (x • v) = f (j v)

/-- Linear action. -/
def play (hr : Over j) : D.keyboard i →+* Module.End D.E.R V where
  toFun a := {
    r.use a with
    map_smul' := fun x v => by
      obtain ⟨_,h,h'⟩ := hr x
      exact r.transfer r h _ h' a v
  }
  map_one' := LinearMap.ext fun v => r.bijective.injective (r.embed_use 1 v)
  map_zero' := LinearMap.ext fun v => r.bijective.injective
    ((r.embed_use 0 v).trans (map_zero _).symm)
  map_mul' a b := LinearMap.ext fun v => r.bijective.injective (by
    change r.embed (r.use (a*b) v) = r.embed (r.use a (r.use b v))
    rw [embed_use,embed_use,embed_use]
    rfl)
  map_add' a b := LinearMap.ext fun v => r.bijective.injective (by
    change r.embed (r.use (a+b) v) = r.embed (r.use a v + r.use b v)
    rw [map_add,embed_use,embed_use,embed_use]
    rfl)

end Reader

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
