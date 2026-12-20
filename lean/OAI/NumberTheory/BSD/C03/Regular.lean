module
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C03.SyncChart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place
open ShaFiniteness Stage Obj HeckeWeil.AR

variable {A : AC} [A.Tensor] (v : A.Place)

@[implicit_reducible] def chart (t : ℝ) : SyncChart A A.C where
  F := v.red t
  obj := v.R t
  link B := (v.red t).root B.obj
  spec := v.spec t
  wt := A.dlen
  scale := v.n * (max t 0)

abbrev Sync (t : ℝ) (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber)
    (g : v.R t B ⟶ₒ v.R t D) : Prop :=
  (v.chart t).Sync B D ((v.chart t).link B) ((v.chart t).link D) f g

def Regular (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) : Prop :=
  ∀ t, ∃ g, v.Sync t B D f g

/-- Specialize the arrow, zero if impossible. -/
def rhom (t : ℝ) (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) : v.R t B ⟶ₒ v.R t D :=
  (v.chart t).rhom B D f

def Bireg (B D : A.Bundle) (e : B.fiber ≅ₒ D.fiber) : Prop :=
  ∀ t, ∃ g : v.R t B ≅ₒ v.R t D, v.Sync t B D e.hom g.hom

variable {v} {t : ℝ} {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}
  {e : B.fiber ≅ₒ D.fiber} {g : v.R t B ⟶ₒ v.R t D}

theorem Sync.rhom_eq (h : v.Sync t B D f g) :
    v.rhom t B D f = g := SyncChart.Sync.rhom_eq h

theorem Regular.sync (h : v.Regular B D f) (t : ℝ) :
    v.Sync t B D f (v.rhom t B D f) :=
  SyncChart.sync_rhom (h t)

theorem Bireg.regular (h : v.Bireg B D e) : v.Regular B D e.hom := by
  intro t
  obtain ⟨g,hg⟩ := h t
  exact ⟨_,hg⟩

/-- The specialized isomorphism. -/
def Bireg.redIso (h : v.Bireg B D e) (t : ℝ) : v.R t B ≅ₒ v.R t D where
  hom := v.rhom t B D e.hom
  bijective := by
    obtain ⟨g,hg⟩ := h t
    rw [hg.rhom_eq]
    exact g.bijective

@[simp] theorem Bireg.redIso_hom (h : v.Bireg B D e) (t : ℝ) :
    (h.redIso t).hom = v.rhom t B D e.hom := rfl

theorem Bireg.sync (h : v.Bireg B D e) (t : ℝ) :
    v.Sync t B D e.hom (h.redIso t).hom :=
  h.regular.sync t

theorem sync_iff :
    v.Sync t B D f g ↔
      ((v.red t).prodIso B.obj D.obj).hom.map
        (v.spec t (B ×ᵦ D) f.graph) = g.graph := by
  unfold Sync SyncChart.Sync SyncChart.spec'
  change (((v.red t).root (B.obj ×ₒ D.obj)).change
    (((v.red t).root B.obj).prod ((v.red t).root D.obj))).hom.map
    (v.spec t (B ×ᵦ D) f.graph) = g.graph ↔ _
  rw [AddFun.Link.root_change]
  rfl

theorem Sync.graph (h : v.Sync t B D f g) :
    ((v.red t).prodIso B.obj D.obj).hom.map
      (v.spec t (B ×ᵦ D) f.graph) = g.graph :=
  sync_iff.mp h

theorem Sync.map_graph_shorter (h : v.Sync t B D f g) {s} (hst : s ≤ t) :
    ((v.shorter hst B.obj).prodMap (v.shorter hst D.obj)).map g.graph =
      ((v.red s).prodIso B.obj D.obj).hom.map (v.spec s (B ×ᵦ D) f.graph) := by
  have nat : (v.shorter hst B.obj).prodMap (v.shorter hst D.obj) ∘ₒ
      ((v.red t).prodIso B.obj D.obj).hom =
        ((v.red s).prodIso B.obj D.obj).hom ∘ₒ v.shorter hst (B ×ᵦ D).obj := by
    apply Hom.ext
    intro x
    exact Prod.ext (DFunLike.congr_fun (v.shorter_natural hst (B.obj.fst D.obj)) x)
      (DFunLike.congr_fun (v.shorter_natural hst (B.obj.snd D.obj)) x)
  rw [← h.graph, ← Hom.comp_map, nat, Hom.comp_map, v.shorter_spec]

theorem Sync.shorter_comm (h : v.Sync t B D f g) {s} {g'} (h' : v.Sync s B D f g')
    (hst : s ≤ t) :
    v.shorter hst D.obj ∘ₒ g = g' ∘ₒ v.shorter hst B.obj := by
  ext x
  have hz := ((v.shorter hst B.obj).prodMap (v.shorter hst D.obj)).map_mem (g.graph_mem x)
  rw [h.map_graph_shorter, h'.graph] at hz
  exact (Hom.mem_graph.mp hz).symm

/-- An arrow specializing at all durations gives a local arrow. -/
def Regular.toLocal (h : v.Regular B D f) : v.LocalHom B D where
  app t := v.rhom t B D f
  shorter_comm hst := (h.sync _).shorter_comm (h.sync _) hst

@[simp] theorem Regular.toLocal_app (h : v.Regular B D f) (t : ℝ) :
    h.toLocal.app t = v.rhom t B D f := rfl

end OAI.NumberTheory.BSD.AC.Place
