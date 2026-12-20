module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Join

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace BraidAux
abbrev Bit := fixed Bool
@[internal] def off : Bit := ★(false)
@[internal] def on : Bit := ★(true)

variable {I : NSA.Obj.{0}}

def gath (x : (I ×ᵢ Bit) → V.Sub) (i : I) :=
  Sector.pair (x (ipair i off)) (x (ipair i on))
def pick (x : V.Sector) (b : Bit) := if b = off then x.lo else x.hi

@[legal] theorem legal_gath : Legal (@gath G κ C) := by unfold gath; legal
@[legal] theorem legal_pick : Legal (@pick G κ C) := by unfold pick; legal

@[simp] theorem pick_off (x : V.Sector) : pick x off = x.lo := ite_eq_left rfl
@[simp] theorem pick_on (x : V.Sector) : pick x on = x.hi :=
  ite_eq_right (by standardize; decide)
end BraidAux

open BraidAux
variable {I P : NSA.Obj.{0}}

/-- Schematic operation on sectors using a table of their parts as input. -/
structure Braid (f : P → (I → V.Sector) → V.Sector) : Prop where
  lo : Schematic (fun p x => (f p (gath x)).lo)
  hi : Schematic (fun p x => (f p (gath x)).hi)

namespace Braid

theorem read {r : P → I} (l : Legal r) :
    Braid (V := V) (fun p x => x (r p)) := by
  have h (b : Bit) : Schematic (V := V) (fun p x => x (ipair (r p) b)) :=
    .read (by legal)
  exact ⟨(h off).inf (h on),h on⟩

theorem const {c : P → V.Sector} (l : Legal c) :
    Braid (I := I) (fun p _ => c p) :=
  ⟨.const (by legal),.const (by legal)⟩

variable {f g : P → (I → V.Sector) → V.Sector}

theorem reindex {Q : NSA.Obj.{0}} (h : Braid f) {r : Q → P} (l : Legal r) :
    Braid (fun q => f (r q)) :=
  ⟨h.lo.reindex l,h.hi.reindex l⟩

theorem inf (h : Braid f) (k : Braid g) : Braid (fun p x => f p x ⊓ g p x) :=
  ⟨h.lo.inf k.lo, h.hi.inf k.hi⟩
theorem sup (h : Braid f) (k : Braid g) : Braid (fun p x => f p x ⊔ g p x) :=
  ⟨h.lo.sup k.lo, h.hi.sup k.hi⟩

theorem ite (h : Braid f) (k : Braid g) {c : P → Prop} [DecidablePred c] (l : Legal c) :
    Braid (fun p x => if c p then f p x else g p x) := by
  constructor
  · simpa only [apply_ite] using h.lo.ite k.lo l
  · simpa only [apply_ite] using h.hi.ite k.hi l

theorem join {J : NSA.Obj.{0}} [G.Small J] {F : P → (I → V.Sector) → J → V.Sector}
    (h : Braid (fun p x => F (ifst p) x (isnd p))) :
    Braid (fun p x => Sector.join (F p x)) :=
  let a := Schematic.join (f := fun p j x => (F p (gath x) j).lo) h.lo
  let b := Schematic.join (f := fun p j x => (F p (gath x) j).hi) h.hi
  ⟨a.inf b,b⟩

end Braid

theorem IDC.braid {d : ℕˢ} (h : V.IDC d) [Testable I]
    {x : I → V.Sector} (lx : Legal x)
    (f : ℕˢ → I → (I → V.Sector) → V.Sector)
    (b : Braid (fun p => f (ifst p) (isnd p))) :
    ∃ y : ℕˢ → I → V.Sector, Legal y ∧ y 0 = x ∧
      ∀ t < d, ∀ i, y (t+1) i = f t i (y t) := by
  let z (p : I ×ᵢ Bit) := pick (x (ifst p)) (isnd p)
  let step (t : ℕˢ) (p : I ×ᵢ Bit) w := pick (f t (ifst p) (gath w)) (isnd p)
  have b' : Braid (fun p : ℕˢ ×ᵢ I ×ᵢ Bit => f (ifst p) (ifst (isnd p))) := by
    simpa using b.reindex (r := fun p : ℕˢ ×ᵢ I ×ᵢ Bit => ipair (ifst p) (ifst (isnd p)))
      (by legal)
  obtain ⟨w,lw,w0,s⟩ := h (x := z) (by legal) (f := step)
    (b'.lo.ite b'.hi (c := fun p => isnd (isnd p) = off) (by legal))
  refine ⟨fun t => gath (w t),by legal, ?_,fun t k i => ?_⟩
  · funext; simp [w0,z,gath]
  · simp [gath,s t k,step]

end OAI.NumberTheory.RankCircuits.HX.Obj
