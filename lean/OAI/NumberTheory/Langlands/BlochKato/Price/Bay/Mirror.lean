module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Optic
public import OAI.NumberTheory.Langlands.BlochKato.Price.DuoSite

/-!
# Site of optics at an interior break
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

/-- Access to the opposite site; keep the path construction independent
of the typed vocabulary until closure. -/
structure Mirror (A : Site O) where
  u : A.Frame
  op : Site O
  v : op.Frame
  back : op.R ≃ₗ[O] A.R
  mul (x y) : back (x*y) = back y * back x
  e : back op.e = A.e
  obj (x) : op.Obj x ↔ A.Obj (back x)
  t (x y) : back (op.t x y) = A.t (back x) (back y)
  go {I : Type} (g : Turn I) (x) : back (g.go op x) = g.undo A (fun i => back (x i))

namespace Mirror

variable (m : Mirror A)

abbrev send := m.back.symm

@[simp] lemma loop (x) : m.back (m.send x) = x := m.back.apply_symm_apply x

lemma send_e : m.send A.e = m.op.e := m.back.injective (by rw [loop,m.e])

lemma send_obj {x} (h : A.Obj x) : m.op.Obj (m.send x) := by rwa [m.obj,m.loop]

variable (D)

def duo : Duo A m.op (opticDraft D) where
  j := ((twin D).flip.comp m.back.toLinearMap).flip
  mul a b c d := by
    show plug (twin D a _) (twin D c _) = twin D _ (m.back _)
    rw [twin_plug,m.mul]; rfl
  t a b c d := by
    show weave (twin D a _) (twin D c _) = twin D _ (m.back _)
    rw [twin_weave,m.t]; rfl
  e := by show twin D _ (m.back _) = _; rw [m.e]; rfl
  obj ha hb := twin_obj D ha ((m.obj _).1 hb)

/-- Label coherence turns directly by the arrows in use. -/
structure Flag where
  p : A.R × m.op.R
  q : A.R × m.op.R
  z : Opt D
  ok : (m.duo D).parade.Map p q z

private lemma natural (g : Turn (m.Flag D)) :
    let twist := fun a : m.Flag D → A.R × m.op.R =>
      twin D (g.go A (fun x => (a x).1)) (m.back (g.go m.op (fun x => (a x).2)))
    plug (twist Flag.q) (g.src.opt Flag.z) = plug (g.tgt.opt Flag.z) (twist Flag.p) := by
  dsimp only
  rw [m.go,m.go]
  apply g.natural
  intro i
  exact ⟨i.ok.source.1,(m.obj _).1 i.ok.source.2,
    i.ok.target.1,(m.obj _).1 i.ok.target.2,i.ok.left,i.ok.right⟩

lemma good : (m.duo D).Good where
  both x := by
    obtain ⟨p,h⟩ := houses x
    refine ⟨(peb p,m.send (peb p)),⟨D.obj _,m.send_obj (D.obj _)⟩,?_⟩
    show plug (twin D (peb p) (m.back (m.send (peb p)))) x = x ∧
      plug x (twin D (peb p) (m.back (m.send (peb p)))) = x
    rw [m.loop]
    exact ⟨h.left,h.right⟩
  L h := m.natural D (.l ⟨_,_,_,h⟩)
  Rho h := m.natural D (.r ⟨_,_,_,h⟩)
  B h k := m.natural D (.b ⟨_,_,_,h⟩ ⟨_,_,_,k⟩)
  assoc h k j := m.natural D (.a ⟨_,_,_,h⟩ ⟨_,_,_,k⟩ ⟨_,_,_,j⟩)

/-- Optic site. -/
def optic : Site O := (m.duo D).site (m.good D)

def receive : A.Hom (m.optic D) := (m.duo D).left (m.good D)

def depart : m.op.Hom (m.optic D) := (m.duo D).right (m.good D)

lemma receive_apply (x) : m.receive D x = twin D x A.e := by
  show twin D x (m.back _) = _
  rw [m.e]

lemma depart_send (x) : m.depart D (m.send x) = twin D A.e x := by
  show twin D _ (m.back _) = _
  rw [m.loop]

variable {I : Type}

lemma go₀ (g : Turn I) (x y) :
    g.go (m.optic D) (fun i => twin D (x i) (m.back (y i))) =
    twin D (g.go A x) (m.back (g.go m.op y)) := by
  cases g with
  | l i => exact (m.duo D).L (m.good D) (x i) (y i)
  | r i => exact (m.duo D).Rho (m.good D) (x i) (y i)
  | b i j => exact (m.duo D).B (m.good D) (x i) (y i) (x j) (y j)
  | a i j k => exact (m.duo D).A (m.good D) (x i) (y i) (x j) (y j) (x k) (y k)

lemma go_optic (g : Turn I) (x y) :
    g.go (m.optic D) (fun i => twin D (x i) (y i)) =
      twin D (g.go A x) (g.undo A y) := by
  simpa only [m.go,m.loop] using m.go₀ D g x (fun i => m.send (y i))

/-- Transport the frame via the incoming site. -/
def frame : (m.optic D).Frame where
  c j := m.receive D (m.u.c j)
  r j := m.receive D (m.u.r j)
  ce j := by rw [← (m.receive D).e,← (m.receive D).mul,m.u.ce]
  er j := by rw [← (m.receive D).e,← (m.receive D).mul,m.u.er]
  rc i j := by
    rw [← (m.receive D).mul,m.u.rc]
    split
    · exact (m.receive D).e
    · exact map_zero _
  cr j := by rw [← (m.receive D).mul]; exact (m.receive D).obj (m.u.cr j)
  c0 := by rw [m.u.c0,(m.receive D).e]
  r0 := by rw [m.u.r0,(m.receive D).e]
