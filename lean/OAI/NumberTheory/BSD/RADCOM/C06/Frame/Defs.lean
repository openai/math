module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Positions
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenDefs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet

/-- Unperturbed width. -/
def base (p : Finset Pos) : HMat ℕ := (1/2 : ℚ) • HMat.diagId (marks p)

/-- Usable perturbation. -/
structure Ok (p : Finset Pos) (W : HMat ℕ) : Prop extends W.Width (marks p) where
  pdf : (W + base p).PD (marks p)

def box (p : Finset Pos) : Set (HMat ℕ) := {W | Ok p W}

def Good (Ω : Set Pos) (W : HMat ℕ) : Prop := ∃ p : Finset Pos, (↑p : Set Pos) ⊆ Ω ∧ Ok p W

lemma Ok.width {p : Finset Pos} {W} (h : Ok p W) : W.Width (marks p) := h.toWidth

lemma Ok.good {p : Finset Pos} {Ω : Set Pos} {W} (h : Ok p W) (hp : (↑p : Set Pos) ⊆ Ω) :
    Good Ω W := ⟨p,hp,h⟩

lemma Good.mono {Ω Ω' : Set Pos} {W} (h : Good Ω W) (e : Ω ⊆ Ω') :
    Good Ω' W := by
  obtain ⟨p,hp,h⟩ := h
  exact h.good (hp.trans e)

/-- Perturbation corresponding to t times base. -/
def radial (p : Finset Pos) (t : ℚ) : HMat ℕ := t • base p - base p

/-- Scale underlying width on the pattern. -/
def scale (p : Finset Pos) (W : HMat ℕ) (t : ℚ) : HMat ℕ :=
  t • (W + base p) - base p

abbrev swapAxes (x y : Pos) : ℕ → ℕ := axisMap (Equiv.swap x y)

/-- Symmetric frame data. Actual position universe is used in `Frame.Valid`. -/
structure Frame (T : Tower) (C : Sheet) where
  /-- Values on width perturbations. -/
  obj : HMat ℕ → C.Ob
  /-- Multiplication by a section. -/
  map : HMat ℕ → HMat ℕ → T.A → C.Arr
  /-- Symmetry witness for a swap. No mutual compatibility imposed. -/
  sw : Pos → Pos → HMat ℕ → C.Arr
  map_on (u v s) : map u v s :ₒ obj u ⟶ obj v
  sw_on (x y u) : sw x y u :ₒ obj u ⟶ obj (u.ren (swapAxes x y))

namespace Frame

variable {T : Tower} {C : Sheet} (F : Frame T C)

@[simp] lemma src_map (u v s) : (F.map u v s).src = F.obj u := (F.map_on ..).src
@[simp] lemma tgt_map (u v s) : (F.map u v s).tgt = F.obj v := (F.map_on ..).tgt
@[simp] lemma src_sw (x y u) : (F.sw x y u).src = F.obj u := (F.sw_on ..).src
@[simp] lemma tgt_sw (x y u) : (F.sw x y u).tgt = F.obj (u.ren (swapAxes x y)) :=
  (F.sw_on ..).tgt

/-- Underlying pencil. -/
def pen (p : Finset Pos) : Pen T C where
  supp := marks p
  dom := box p
  obj := F.obj
  map := F.map
  map_on := F.map_on

/-- Underlying pencil in positive definite width convention. -/
def pd (p : Finset Pos) : Pen T C where
  supp := marks p
  dom := Pen.pdDom (marks p)
  obj u := F.obj (u - base p)
  map u v := F.map (u - base p) (v - base p)
  map_on _ _ _ := F.map_on ..

@[simp] lemma pen_supp (p) : (F.pen p).supp = marks p := rfl
lemma pen_dom (p) : (F.pen p).dom = box p := rfl
@[simp] lemma mem_pen_dom (p u) : u ∈ (F.pen p).dom ↔ Ok p u := Iff.rfl
@[simp] lemma pen_obj (p) : (F.pen p).obj = F.obj := rfl
@[simp] lemma pen_map (p) : (F.pen p).map = F.map := rfl

@[simp] lemma pd_supp (p) : (F.pd p).supp = marks p := rfl
lemma pd_dom (p) : (F.pd p).dom = Pen.pdDom (marks p) := rfl
@[simp] lemma mem_pd_dom (p u) : u ∈ (F.pd p).dom ↔ u.PD (marks p) := Iff.rfl
@[simp] lemma pd_obj (p u) : (F.pd p).obj u = F.obj (u - base p) := rfl
@[simp] lemma pd_map (p u v) :
    (F.pd p).map u v = F.map (u - base p) (v - base p) := rfl

/-- Exactness and symmetry. -/
structure Valid [C.Linear KB] (Ω : Set Pos) : Prop where
  ex {p : Finset Pos} : (↑p : Set Pos) ⊆ Ω → (F.pen p).Ex
  linear {p : Finset Pos} : (↑p : Set Pos) ⊆ Ω → (F.pen p).Linear
  sw_iso {x y u} : Sw Ω x y → Good Ω u → (F.sw x y u).Iso
  sw_nat {x y u v s} : Sw Ω x y → Good Ω u → Good Ω v → s ∈ T.H (v-u) →
    F.map (u.ren (swapAxes x y)) (v.ren (swapAxes x y)) (T.ren (swapAxes x y) s)
      ⊚ F.sw x y u = F.sw x y v ⊚ F.map u v s

/-- Rank at a perturbation. -/
abbrev r [C.Length] (W : HMat ℕ) : ℝ := (F.obj W).rk

/-- Growth control. -/
def Tame [C.Length] (Ω : Set Pos) : Prop :=
  ∀ ⦃p : Finset Pos⦄, (↑p : Set Pos) ⊆ Ω → ∀ t : ℚ, 0 < t →
    F.r (radial p t) = (t : ℝ) ^ p.card * F.r 0

structure Ready [C.Linear KB] [C.Length] (Ω : Set Pos) : Prop extends F.Valid Ω where
  tame : F.Tame Ω

/-- Equivariant natural transformation. -/
structure Hom (Ω : Set Pos) (G : Frame T C) (a : HMat ℕ → C.Arr) : Prop where
  on {u} : Good Ω u → a u :ₒ F.obj u ⟶ G.obj u
  natural {u v s} : Good Ω u → Good Ω v → s ∈ T.H (v-u) →
    G.map u v s ⊚ a u = a v ⊚ F.map u v s
  comm {x y u} : Sw Ω x y → Good Ω u →
    G.sw x y u ⊚ a u = a (u.ren (swapAxes x y)) ⊚ F.sw x y u

/-- Arrow at default extends to an equivariant natural transformation. -/
def Ent (Ω : Set Pos) (G : Frame T C) (f : C.Arr) : Prop :=
  ∃ a, F.Hom Ω G a ∧ a 0 = f

/-! Restrict position universe. -/

variable {F} {Ω Ω' : Set Pos}

lemma Valid.mono [C.Linear KB] (h : F.Valid Ω) (e : Ω' ⊆ Ω) : F.Valid Ω' where
  ex hp := h.ex (hp.trans e)
  linear hp := h.linear (hp.trans e)
  sw_iso s hu := h.sw_iso (s.mono e) (hu.mono e)
  sw_nat s hu hv := h.sw_nat (s.mono e) (hu.mono e) (hv.mono e)

lemma Tame.mono [C.Length] (h : F.Tame Ω) (e : Ω' ⊆ Ω) : F.Tame Ω' :=
  fun _ hp => h (hp.trans e)

lemma Ready.mono [C.Linear KB] [C.Length] (h : F.Ready Ω) (e : Ω' ⊆ Ω) : F.Ready Ω' :=
  ⟨h.toValid.mono e, h.tame.mono e⟩

variable {G : Frame T C}

lemma Hom.mono {a} (h : F.Hom Ω G a) (e : Ω' ⊆ Ω) : F.Hom Ω' G a where
  on hu := h.on (hu.mono e)
  natural hu hv := h.natural (hu.mono e) (hv.mono e)
  comm s hu := h.comm (s.mono e) (hu.mono e)

lemma Ent.mono {f} (h : F.Ent Ω G f) (e : Ω' ⊆ Ω) : F.Ent Ω' G f := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha.mono e,rfl⟩

lemma Hom.pen {a} {p : Finset Pos} (h : F.Hom Ω G a) (hp : (↑p : Set Pos) ⊆ Ω) :
    (F.pen p).Hom (G.pen p) a where
  on hu := h.on ⟨_, hp, hu.1⟩
  natural hu hv := h.natural ⟨_, hp, hu.1⟩ ⟨_, hp, hv.1⟩

lemma Hom.ent {a} (h : F.Hom Ω G a) : F.Ent Ω G (a 0) := ⟨a,h,rfl⟩

/-! Constructor allowing junk on unused entries. -/

open scoped Classical in
def of (X : HMat ℕ → C.Ob) (f : HMat ℕ → HMat ℕ → T.A → C.Arr)
    (s : Pos → Pos → HMat ℕ → C.Arr) : Frame T C where
  obj := X
  map u v t := if f u v t :ₒ X u ⟶ X v then f u v t else (X u).zero (X v)
  sw x y u :=
    if s x y u :ₒ X u ⟶ X (u.ren (swapAxes x y)) then s x y u
    else (X u).zero (X (u.ren (swapAxes x y)))
  map_on _ _ _ := by
    split
    · assumption
    · exact ⟨rfl,rfl⟩
  sw_on _ _ _ := by
    split
    · assumption
    · exact ⟨rfl,rfl⟩

variable {X : HMat ℕ → C.Ob} {f : HMat ℕ → HMat ℕ → T.A → C.Arr}
variable {s : Pos → Pos → HMat ℕ → C.Arr}

@[simp] lemma of_obj : (of X f s).obj = X := rfl

lemma of_map {u v t} (h : f u v t :ₒ X u ⟶ X v) :
    (of X f s).map u v t = f u v t := by simp [of,h]

lemma of_sw {x y u} (h : s x y u :ₒ X u ⟶ X (u.ren (swapAxes x y))) :
    (of X f s).sw x y u = s x y u := by simp [of,h]

instance : Inhabited (Frame T C) :=
  ⟨of (fun _ => 0) (fun _ _ _ => (0 : C.Ob).id) (fun _ _ _ => (0 : C.Ob).id)⟩

end Frame
end OAI.NumberTheory.BSD.RADCOM.SF
