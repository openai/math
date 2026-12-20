module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Draw
public import OAI.NumberTheory.BSD.Central.Deck.Ext
public import OAI.NumberTheory.BSD.C03.Strong.Ops
public import OAI.NumberTheory.BSD.C03.Strong.BundleOps
public import OAI.NumberTheory.BSD.C08.Ext.SyncLat

/-!
# Vertical cells

At a vertical query the kernel does not involve the inner index.
We can choose the canonical sleeve on it *and* on its extension to the
inner-limit deck. These sleeves are genuinely linked by the inner transport.
The second sleeve is explicitly a shift and before shifting has a pose.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Mid

variable {G : PhaseGroup} {B D : Deck G} {z : B.Ext D}

namespace Cell
variable {a : B.A.N.Obj} {K : Mold B a} (k : K.Good)

@[implicit_reducible] def base : B.A.Bundle :=
  (B.A.nb a).sub K.cut k.good

@[implicit_reducible] def S : B.A.Bundle :=
  B.v.tw K.shift (base k)

def incl : (S k).fiber ⟶ₒ B.A.nG.obj a :=
  K.cut.incl

theorem sleeve : K.Sleeve (S k) (incl k) := .canonical k

theorem form : (S k).form = B.v.shift K.shift (base k).form := B.v.form_tw ..

@[implicit_reducible] def pose : (B.A.nb a).Pose (base k) where
  bar := B.A.nb a
  π := (B.A.nb a).id
  ι := (B.A.nb a).incl K.cut k.good
  surjective := Function.surjective_id
  injective := ((B.A.nb a).incl K.cut k.good).injective_iff.mp K.cut.incl_injective
  strict := (B.A.nb a).isStrict_incl k.good

theorem lo : (pose k).lo = ⊥ := by
  rw [← (pose k).ker_π]
  exact Hom.ker_eq_bot.mpr Function.injective_id

theorem hi : (pose k).hi = K.cut :=
  (Hom.id_comap _).trans K.cut.range_incl

variable {d : D.A.N.Obj} (g : z.F.Link (B.A.nb a) (D.A.nb d))

@[implicit_reducible] def push (K : Mold B a) : Mold D d := ⟨g.fiber.cut K.cut, K.shift⟩

include k in
theorem good : (push g K).Good := z.code g k.code

@[implicit_reducible] def link : z.F.Link (S k) (S (good k g)) :=
  (g.sub rfl k.good).tw z.place.bare K.shift

theorem link_incl :
    (link k g).fiber.relHom g.fiber (incl k) (incl (good k g)) :=
  g.fiber.rel_incl rfl

include k in
theorem mom : (push g K).mom = K.mom := by
  rw [← (sleeve (good k g)).absMean, (link k g).law_eq, (sleeve k).absMean]

theorem defect (K : Mold B a) :
    d.vol - len (push g K).cut = a.vol - len K.cut :=
  congrArg₂ (· - ·) g.fiber.vol (g.fiber.len_cut _)

end Cell

theorem push_clear {X : B.A.Bundle} {Y : D.A.Bundle} (g : z.F.Link X Y)
    {V : X.Cut} (h : X.Clear V) : Y.Clear (g.fiber.cut V) :=
  D.clear_of_fixed (z.code g (B.code_clear h))
    (fun _ => by rw [z.tr g (B.code_clear h), B.tr_clear h])

variable {I : Type} {u : Ultrafilter I} {r : BareRate u}
variable {C : AC} [C.Tensor] {P : AC.Transport u (fun _ => D.A) C}
variable {a : I → B.A.N.Obj} {d : I → D.A.N.Obj} {y : C.G.Obj}
variable (g : ∀ i, z.F.Link (B.A.nb (a i)) (D.A.nb (d i)))
variable (h : P.G.Link (fun i => D.A.nG.obj (d i)) y)

include h

theorem syncBase (r : BareRate u) (f : Facet) :
    D.SyncBase r f (fun i => D.A.nb (d i)) :=
  ⟨fun _ => D.A.nb_neutral _, fun _ => r.of_tendsto (tendsto_vol h)⟩

theorem push_sync [UFree u] (hr : r = BareRate.base u)
    (V V' : ∀ i, (B.A.nb (a i)).Cut)
    (code : ∀ i, B.Code (B.A.nb (a i)) (V i)) (clear : ∀ i, (B.A.nb (a i)).Clear (V' i))
    (tiny : Tendsto (fun i => dist (V i) (V' i)) u (𝓝 0)) :
    D.Sync r .ver (fun i => D.A.nb (d i))
      (fun i w => (g i).fiber.cut (B.tr (B.A.nb (a i)) (V i) w)) := by
  refine Deck.Sync.ver ((syncBase h r .ver).bound rfl)
    (fun i => z.code (g i) ((code i).tr 1)) ?_
    ⟨_, fun i => push_clear (g i) (clear i), ?_⟩
  · intro i w
    rw [B.tr_one (code i)]
    exact z.tr (g i) (code i) w
  · rw [hr, BareRate.base_tiny]
    refine tiny.congr fun i => ?_
    rw [B.tr_one (code i)]
    simp only [dist_eq_d1, d1_eq, gap_eq, ← (g i).fiber.cut_inf, (g i).fiber.len_cut]

namespace Cell

theorem sync [UFree u] (hr : r = BareRate.base u)
    {K : ∀ i, Mold B (a i)} (k : ∀ i, (K i).Good)
    (full : Tendsto (fun i => (a i).vol - len (K i).cut) u (𝓝 0)) :
    D.SyncPose r .ver (fun i w => pose (good ((k i).tr w) (g i))) where
  lo := (syncBase h r .ver).bot.congr fun _ _ => (lo _).symm
  hi :=
    (push_sync g h hr _ (fun _ => ⊤) (fun i => (k i).code)
      (fun _ => (B.A.nb_neutral _).clear_top)
      (full.congr fun i => (dist_top (K i).cut).symm)
    ).congr fun i w => (hi (good ((k i).tr w) (g i))).symm

end Cell
end OAI.NumberTheory.BSD.C10.Mid
