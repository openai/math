module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Rain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Pier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Gust.Redirect

/-!
# Motions to and from the horizon

* enter: constant wires from H
* land: sample out to H
* intern: evaluate at a row; output vertical

Here H denotes the horizontal stock, not a scenario over a different
script. Only the active motion is described here; see `Rain`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter WireSys Diagonal
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
    {s : Stage σ S} {p : Pontoon K S} {M I : Type} {A : UFrame M}

def reef (s : Stage σ S) (A : UFrame M) (r : S.Region) : (stall s A).Region :=
  (extent s A).cls fun _ => r

namespace Pier
variable (v : Pier s p A) (U : UFrame I)

@[instance_reducible]
def enter : Vane (TFun.id K) (yacht s A) p.raft (fun _ : I => v.up.raft) :=
  projection ⟨Junction.along U (fun _ => v.outlook.anchor)⟩

theorem enter_line {X} (q : p.raft.sys.pred X) :
    (v.enter U).Line (X := X) q (fun _ => v.outlook.anchor q) :=
  projection_line.mpr (Junction.along_rel U _ _)

theorem enter_fresh {v : Pier s p A} (h : v.Built) :
    (v.enter U).Fresh U S id (reef s A) where
  valid := Junction.valid_along U _
  guards r _ X p hp :=
    ⟨_,projection_line.mp (v.enter_line U p),.of_forall fun _ =>
      h.holds (X := yacht s A X) (fun _ => p) r (fun _ => hp)⟩

section

@[instance_reducible]
def lowerSlot (a : interval s (M := M)) : Slot (yacht s A) (TFun.id K) where
  z := readFace s A a
  sq := {
    toAI := AI.refl (AF.id _)
    mul X Y := by
      change (aid _ ≫ₐ aid _) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ aid _
      simp
    unit := by
      change (aid _ ≫ₐ aid _) ≫ₐ aid _ = aid _
      simp
  }

@[instance_reducible]
def middleSlot (m : M) : Slot (yacht s A) s.root where
  z := look s A m
  sq := {
    toAI := AI.refl s.root.toAF
    mul X Y := by
      change (aid _ ≫ₐ aid _) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ aid _
      simp
    unit := by
      change (aid _ ≫ₐ aid _) ≫ₐ aid _ = aid _
      simp
  }

variable (scan : I → interval s (M := M))

@[instance_reducible]
def land : Vane (yacht s A) (TFun.id K) v.up.raft (fun _ : I => p.raft) where
  slot i := lowerSlot (scan i)
  gust := v.outlook.sample.redirect U scan

theorem land_line {X} (q : interval s (M := M) → p.raft.sys.pred X) :
    (v.land U scan).Line (X := X) (v.cards.cls q) (q ∘ scan) := by
  unfold Vane.Line
  change (v.land U scan).gust.rel _ (fun i => p.raft.sys.pre (aid _) _)
  simp_rw [p.raft.sys.pre_aid]
  exact v.outlook.sample.redirect_rel U scan rfl

variable {v U scan}

theorem land_fresh (h : v.Built) (hs : Tendsto scan U.f (extent s A).f) :
    (v.land U scan).Fresh U S (reef s A) id where
  valid := v.outlook.sample.valid_redirect hs v.outlook.sample_valid
  guards r hr :=
    v.outlook.sample.guards_redirect hs (v.outlook.sample_guards h.buffered r hr)

end

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
    {G : Stock K S} (g : Sky s G p.hull)
    (month : I → M) {d : I → ℝ} (hd : ∀ i, 0 < d i)

@[instance_reducible]
def intern : Vane (yacht s A) s.root v.up.raft (foils s hd) where
  slot i := middleSlot (month i)
  gust := v.outlook.gust U g month hd

variable {v g U month hd}

theorem intern_iff {X} {x y} :
    (v.intern U g month hd).Line (X := X) x y ↔
    (v.outlook.gust U g month hd).rel (X := yacht s A X) x y :=
  iff_of_eq (congrArg ((v.outlook.gust U g month hd).rel (X := yacht s A X) x)
    (funext fun i => (foils s hd i).sys.pre_aid (y i)))

theorem intern_line {X} (q : interval s (M := M) → p.raft.sys.pred X)
    {y} (h : ∀ i, Surf g (hd i) (X := s.root X)
      (fun a => q ⟨month i,a⟩) (y i)) :
    (v.intern U g month hd).Line (X := X) (v.cards.cls q) y :=
  intern_iff.mpr (v.outlook.gust_rel (X := yacht s A X) q h)

variable {t : Tie G p.hull} (hg : g.Laws t)
include hg

theorem intern_hor {X} (q : p.raft.sys.pred X) :
    (v.intern U g month hd).Line (X := X) (v.outlook.anchor q)
      (fun i => (g.w.hor (hd i)).sb q) :=
  intern_iff.mpr (v.outlook.anchor_gust hg ..)

theorem intern_fresh (h : v.Built) (ht : t.Laws) (lim : Tendsto month U.f A.f) :
    (v.intern U g month hd).Fresh U S (reef s A) (plot s) :=
  letI := p.sound_hull
  ⟨v.outlook.gust_valid hg lim, v.outlook.gust_guards hg ht h.buffered⟩

theorem intern_res (lim : Tendsto month U.f A.f) (small : Tendsto d U.f (𝓝[>] 0))
    {X} (q : Sb (G.F X)) :
    (v.intern U g month hd).Line (X := X) (v.outlook.anchor (t.res.sb q))
      (fun i => g.w.cut (d i) q) := by
  let := p.sound_hull
  apply intern_iff.mpr
  apply (v.outlook.gust_valid hg lim).close (v.outlook.anchor_gust hg ..)
  exact (thin_valid g.w U hd).same
    (projection_line.mp (thin_line g.w U hd (t.res.sb q)))
    (projection_line.mp (thin_res hd hg.weather small q))

end Pier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
