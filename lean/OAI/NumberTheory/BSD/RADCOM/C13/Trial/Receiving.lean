module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Center
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxSubmodel
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Shift

/-!
# Matching across the centering

Cargo and all generators are transported through the deck.
Thus the diagonal identification of the cargo as a cone gives an
identification at center.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

namespace Run
variable [EvalTheory] {r : Route} {B : Box} {ta tw : ℚ} {e L : ℝ}
    (x : Run r B ta tw e L)
open Sheet

def Fly (U V : r.D.G.Cut) : Prop :=
  Portal x.F₀ r.pin r.ctr x.ender (U * (r.D.η.ob r.H).full) V

lemma carry [Match.Service] {ι : Type} {U V : ι → r.D.G.Cut}
    (h : ∀ i, x.Fly (U i) (V i)) :
    ∃ f : r.D.G.Arr,
      (f :ₒ r.D.η.ob (r.fromPin.obj B B.mass * r.H) ⟶ r.D.η.ob (r.aim.obj B B.mass)) ∧
      f.Iso ∧ ∀ i, shiftCut r.H f (U i) = V i := by
  choose X lex pin ctr using h
  let p : r.D.IsoSatParams :=
    { gc := Set.range (fun i => X i r.pin) ∪ Set.range (fun i => X i r.ctr) }
  obtain ⟨M, hm⟩ := Match.Service.compare r.frame r.D.extended r.stock.sat p
    (fun _ : Unit => x.F) (fun _ => x.deck.input)
  have eq : r.pin + (r.ctr - r.pin) = r.ctr := by abel
  have iso := hm.specIso () (x.subset x.pin_mem)
  rw [eq] at iso
  have on := r.D.η.arr_on x.ender_on
  refine ⟨r.D.η.arr x.ender ⊚ M () r.pin, ?_, ?_, ?_⟩
  · rw [← x.pin_gen]
    exact on.comp iso.on
  · exact (r.D.η.iso_arrT x.ender_iso).comp iso.iso (by rw [on.src, iso.on.tgt])
  · intro i
    have hmap := hm.map () x.pin_mem x.subset (lex i)
    rw [eq] at hmap
    rw [shiftCut, Arr.map_comp, ← pin, hmap (.inl ⟨i,rfl⟩) (.inr ⟨i,rfl⟩), ctr]

lemma product : x.F.gen.Joint (r.ver B).gen r.hz.gen :=
  (x.deck.product.pushT r.D.η).toJoint

lemma cross {U V}
    (hu : U ≤ ((r.ver B).gen.obj r.tip).full)
    (hv : V ≤ (r.hz.gen.obj r.ray).full) :
    (r.D.η.arr x.ender).map (U * V) = (r.D.η.arr x.f).map U * V := by
  rw [ender,r.D.η.arr_mulT,r.D.η.arr_idT]
  exact Arr.map_mul_id ((r.D.η.arr_on x.opens.on).src.symm ▸ hu) hv

variable [Pen.Laws]

lemma vert {U V} (h : Portal (r.ver B) r.left r.tip x.f U V) :
    x.Fly (U * (r.D.η.ob r.fromPin.Z).full) (V * (r.D.η.ob r.aim.Z).full) := by
  obtain ⟨X,hX,p,c⟩ := h
  have v := r.v_mix B
  have z := frames_mixed r.M r.p
  have box := x.product.cylR x.deck.input.toLex.gen v.lex.gen z.ex.gen
    v.linear.gen z.linear.gen (fun _ _ => Ob.flat _) hX
  refine ⟨_, box.over x.subset, ?_, ?_⟩
  · rw [r.split_pin, box.split (r.left_mem B) r.right_mem, p, mul_assoc]
    change U * (r.D.η.ob (r.hz.obj (hw r.p r.A))).full = _
    rw [r.hz_obj r.Ap, r.D.η.ob_mulT, Ob.full_mul]
    rfl
  · rw [r.split_ctr, box.split (r.tip_mem B) r.ray_mem,
      x.cross (hX.le (r.tip_mem B)) le_rfl,c]
    rfl

variable [MarkerAPI] [PacketAPI]

lemma hori {k} (hk : k ∈ zs r.p) (g t) :
    x.Fly ((r.fromPin.net B B.mass).z k g t) ((r.aim.net B B.mass).z k g t) := by
  let X := fun Q => r.hzPkt Q k g t
  have hX : r.hz.gen.LexCut X :=
    r.M.packets.packet_lexCut (frames_valid r.p) ((frames_valid r.p).row_unitRow hk)
  have p : X r.right = r.fromPin.packZ k g t * (r.D.η.ob r.H).full :=
    r.hz_pkt r.Ap hk g t
  have v := r.v_mix B
  have z := frames_mixed r.M r.p
  have box := x.product.cylL x.deck.input.toLex.gen v.ex.gen z.lex.gen
    v.linear.gen z.linear.gen (fun _ _ => Ob.flat _) hX
  refine ⟨_, box.over x.subset, ?_, ?_⟩
  · have eq : (r.ver B).gen.obj r.left = _ := r.left_gen B
    rw [r.split_pin, box.split (r.left_mem B) r.right_mem, p, ← mul_assoc, eq]
    rfl
  · have on : r.D.η.arr x.f :ₒ (r.ver B).gen.obj r.tip ⟶ r.D.η.ob (r.aim.R.S B B.mass) :=
      r.D.η.arr_on x.opens.on
    rw [r.split_ctr, box.split (r.tip_mem B) r.ray_mem,
      x.cross le_rfl (hX.le r.ray_mem), Arr.map_full on.src,
      (r.D.η.iso_arrT x.opens.iso).epi.im,on.tgt]
    rfl

lemma move [Match.Service] [LoomTheory] {τ X} (cargo : x.Cargo τ X) :
    (r.D.η.arr x.ender).map (X r.ctr) = cone r.p r.aim B e L τ := by
  let ι := Option (Box ⊕ (↥(Y r.d) × r.T.E.dyadic × ℝ) ⊕ (↥(zs r.p) × r.T.E.dyadic × ℝ))
  let tag (l : Loom r.D r.T.E.dyadic) (U : r.D.G.Cut) : ι → r.D.G.Cut
    | none => U
    | some (.inl C) => (l.net B B.mass).box C
    | some (.inr (.inl (k,g,t))) => (l.net B B.mass).y k g t
    | some (.inr (.inr (k,g,t))) => (l.net B B.mass).z k g t
  have fly : ∀ i,
      x.Fly (tag r.fromPin (r.bid B e L r.w r.A τ) i)
        (tag r.aim ((r.D.η.arr x.ender).map (X r.ctr)) i) := by
    rintro (_|C|⟨k,g,t⟩|⟨k,g,t⟩)
    · exact ⟨X,cargo.flat.toLexCut,cargo.eq x.v x.z,rfl⟩
    · exact x.vert (x.opens.box C)
    · exact x.vert (x.opens.packet k.2 g t)
    · exact x.hori k.2 g t
  obtain ⟨f,on,iso,maps⟩ := x.carry fly
  have shift : Shift r.fromPin r.aim B B.mass r.H (shape r.p r.w r.A) f :=
    ⟨on, iso, fun {C} _ => maps (some (.inl C)),
      fun hk g t => maps (some (.inr (.inl (⟨_,hk⟩,g,t)))),
      fun hk g t => maps (some (.inr (.inr (⟨_,hk⟩,g,t))))⟩
  exact (maps none).symm.trans
    (shift.cone (((r.src_tight r.wp r.Ap).law τ).generic B B.mass)
      (t := .const (Y _) e L) (Finset.Subset.refl _))

end Run

public theorem receiving [Pen.Laws] [MarkerAPI] [PacketAPI]
    [Match.Service] [LoomTheory] : Receiving := by
  constructor
  intro _ _ _ _ _ _ _ x _ _
  exact x.move

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
