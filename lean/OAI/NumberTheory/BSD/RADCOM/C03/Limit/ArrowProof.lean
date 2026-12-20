module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Tasks
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.ArrowCore
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FullOps
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.SubMap

/-!
# Finishing torsion arrow laws
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.ArrowProofs
open Sheet Filter Topology

section
variable {S : Sheet} [S.Tensor] {f g : S.Arr} {A B C D : S.Ob}

theorem graphRight [S.Rectangle] (h : f :ₒ A ⟶ B) (C : S.Ob) :
    (f * C.id).graph = (A.plusMul B C).map (f.graph * C.full) := by
  rwₒ [Arr.graph, Arr.graph, ← C.im_id, ← Arr.im_mul, ← Arr.im_comp, Ob.plusMul_pair]
  simp [Ob.id_mul]

theorem viaSwap (h : f :ₒ A ⟶ B) (k : g :ₒ C ⟶ D) :
    (D.swap B ⊚ g * f) ⊚ A.swap C = f * g := by
  rwₒ [Ob.swap_nat_on k h, Arr.comp_assoc, Ob.swap_swap, Arr.comp_id]

theorem viaComp (h : f :ₒ A ⟶ B) (k : g :ₒ C ⟶ D) :
    B.id * g ⊚ f * C.id = f * g := by
  rwₒ [← Arr.comp_mul_comp, Arr.id_comp, Arr.comp_id]

theorem vertical (h : f :ₒ A ⟶ B) (k : g :ₒ C ⟶ D) :
    B.id * g ⊚ f * C.id = f * D.id ⊚ A.id * g := by
  rwₒ [viaComp h k, ← Arr.comp_mul_comp, Arr.comp_id, Arr.id_comp]

end

section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable [L.FractionLaws] [L.CutLaws]
variable {x y z x' y' : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut}
variable {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

variable {a b : L.BLink}

theorem both {f f' g g'} (u : x.Arr y f f') (ev : ∀ᶠ i in U, f i = g i) (eq : f' = g') :
    x.Arr y g g' :=
  eq ▸ u.congr ev

variable [∀ i, (W i).Strict] [V.Strict]

omit [L.FractionLaws] [L.CutLaws] in
theorem pm (a b c : L.BLink) :
    (a.plus b * c).Arr ((a*c).plus (b*c))
      (fun i => (a.src i).plusMul (b.src i) (c.src i))
      (a.tgt.plusMul b.tgt c.tgt) :=
  ((BLink.Arr.fst a b).mul (BLink.Arr.id c)).pair
    ((BLink.Arr.snd a b).mul (BLink.Arr.id c))

theorem right (u : x.Arr y f f') (z : L.TLink) :
    (x * z).Arr (y * z)
      (fun i => f i * (z.src i).id) (f' * z.tgt.id) where
  host := u.host.mono fun _ p => p.mul ⟨rfl, rfl⟩
  on := u.on.mul ⟨rfl, rfl⟩
  graph := by
    have d : (x.plus y * z).Arr ((x*z).plus (y*z))
        (fun i => (x.src i).plusMul (y.src i) (z.src i))
        (x.tgt.plusMul y.tgt z.tgt) := by
      refine TLink.Arr.square (pm x.num y.num z.num) ?_ (Ob.plusMul_on ..)
        (Ob.plusMul_nat_on x.q_on y.q_on z.q_on)
      filter_upwards [x.p_on, y.p_on, z.p_on] with i p q r
      exact ⟨Ob.plusMul_on .., Ob.plusMul_nat_on p q r⟩
    rw [graphRight u.on]
    exact (map d (u.graph.mul (TLink.Cut.full z))).congr
      (u.host.mono fun _ p => (graphRight p _).symm)
theorem rightB (u : x.Arr y f f') (z : L.BLink) :
    (x.mulRight z).Arr (y.mulRight z)
      (fun i => f i * (z.src i).id) (f' * z.tgt.id) where
  host := u.host.mono fun _ p => p.mul ⟨rfl, rfl⟩
  on := u.on.mul ⟨rfl, rfl⟩
  graph := by
    have d : (TLink.mulRight (x.plus y) z).Arr ((x.mulRight z).plus (y.mulRight z))
        (fun i => (x.src i).plusMul (y.src i) (z.src i))
        (x.tgt.plusMul y.tgt z.tgt) := by
      refine TLink.Arr.square (pm x.num y.num z) ?_ (Ob.plusMul_on ..)
        (Ob.plusMul_nat_on x.q_on y.q_on ⟨rfl, rfl⟩)
      filter_upwards [x.p_on, y.p_on] with i p q
      exact ⟨Ob.plusMul_on .., Ob.plusMul_nat_on p q ⟨rfl, rfl⟩⟩
    rw [graphRight u.on]
    exact (map d (u.graph.mulRight z)).congr
      (u.host.mono fun _ p => (graphRight p _).symm)

theorem left (u : x.Arr y f f') (z : L.TLink) :
    (z * x).Arr (z * y) (fun i => (z.src i).id * f i) (z.tgt.id * f') :=
  both (comp (comp (TLink.Arr.swap y z) (right u z)) (TLink.Arr.swap z x))
    (u.host.mono fun _ p => viaSwap ⟨rfl, rfl⟩ p) (viaSwap ⟨rfl, rfl⟩ u.on)

theorem mul (u : x.Arr y f f') (v : x'.Arr y' g g') :
    (x * x').Arr (y * y') (f*g) (f'*g') :=
  both (comp (left v y) (right u x'))
    ((u.host.and v.host).mono fun _ p => viaComp p.1 p.2) (viaComp u.on v.on)

theorem leftB (v : a.Arr b g g') (x : L.TLink) :
    (x.mulRight a).Arr (x.mulRight b)
      (fun i => (x.src i).id * g i) (x.tgt.id * g') := by
  refine TLink.Arr.square ((BLink.Arr.id x.num).mul v) ?_
    (Arr.On.mul ⟨rfl, rfl⟩ v.on) (vertical x.q_on v.on)
  filter_upwards [v.host, x.p_on] with i on p
  exact ⟨Arr.On.mul ⟨rfl, rfl⟩ on, vertical p on⟩

theorem mulR (u : x.Arr y f f') (v : a.Arr b g g') :
    (x.mulRight a).Arr (y.mulRight b) (f*g) (f'*g') :=
  both (comp (leftB v y) (rightB u a))
    ((u.host.and v.host).mono fun _ p => viaComp p.1 p.2) (viaComp u.on v.on)

theorem mulL (v : a.Arr b g g') (u : x.Arr y f f') :
    (x.mulLeft a).Arr (y.mulLeft b) (g*f) (g'*f') :=
  both (comp (comp (TLink.Arr.swapRight y b) (mulR u v)) (TLink.Arr.swapLeft a x))
    ((v.host.and u.host).mono fun _ p => viaSwap p.1 p.2) (viaSwap v.on u.on)

theorem laws [L.BundleLaws] : L.ArrowLaws where
  total x y := total x y
  map := map
  comap := comap
  plus := plus
  comp := comp
  mul := mul
  mul_left := mulL
  mul_right := mulR
  incl {x F G} h := by
    refine TLink.Arr.square h.lift.incl ?_ (Ob.incl_on ..)
      (x.q_on.incl_subMap (by rw [Arr.map_comap]; exact inf_le_right))
    filter_upwards [x.p_on] with i p
    exact ⟨(Ob.incl_on ..), p.incl_subMap (by rw [Arr.map_comap]; exact inf_le_right)⟩
  proj {x F G} h := by
    refine TLink.Arr.square (BLink.Arr.id x.num) ?_ (Ob.proj_on ..)
      (Arr.comp_id h.quot.q_on.src).symm
    filter_upwards [h.quot.p_on] with i p
    exact ⟨(Ob.proj_on ..), (Arr.comp_id p.src).symm⟩

end

public theorem arrowTheory : ArrowTheory := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  exact laws

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.ArrowProofs
