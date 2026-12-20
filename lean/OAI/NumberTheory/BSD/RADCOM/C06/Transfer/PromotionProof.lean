module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Rounds
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Supply
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Moves
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MachineMarker
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Services
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Theorem
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.MapTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Promotion: from synthetic wall supply to hybrid markers
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Diagonal UP Filter

section

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

open scoped Topology

variable {T : Tower} {b : Blocks}
local notation "D" => WallDom.rat

theorem acts_of_agree {C : Sheet} [C.Linear KB] {w w' : WallRep C ℤ} {m : MarkMap T C}
    (h : Acts b.s b.l w m) (e : w.Agree (D b.s) w') :
    Acts b.s b.l w' m where
  laws := {
    on := fun hA hH hu => by
      rw [← e.X hA, ← e.X (b.closed.valid hA hH)]
      exact h.laws.on hA hH hu
    one := fun hA => by rw [← e.X hA]; exact h.laws.one hA
    add := h.laws.add
    mul := h.laws.mul
    comm := fun hA hH hu hp => by
      rw [← e.d hA hp, ← e.d (b.closed.valid hA hH) hp]
      exact h.laws.comm hA hH hu hp }
  linear := fun _ hA a => by rw [← e.X hA]; exact h.linear hA a
  cover := fun _ _ _ _ hA hH step pencil => by
    rw [← e.X hA, ← e.X (b.closed.valid (b.closed.valid hA hH) hH)]
    exact h.cover hA hH step pencil

variable [UPTheory] {ι : Type} {U : Ultrafilter ι} {ctrl : Controls E}
variable {C : Sheet} [C.Ab] [C.Length] [C.Tensor] [C.Rectangle] [C.ProductLength]
  {q : PacketRF W P E} {Y : TensorWalls C} {F : C.Map (W.R P)}
  {z : C.Ob → PacketRF W P E}
  (hs : Supplied b q Y F z)

local notation "Y'" => Y.map (diag U C)

include hs

theorem mul_strict {A B} (hA : (D b.l).Valid A) (hB : (D b.r).Valid B) :
    (Y').mul b.l b.r A B = ((Y').X b.s (A + B)).id ∧
    (Y').mul b.l b.r A B = ((Y').X b.l A * (Y').X b.r B).id := by
  have t := hs.std.coherent.on (fun _ hi => b.sub (b.left hi))
    (fun _ hi => b.sub (b.right hi)) b.disj hA hB
  rw [hs.strict hA hB] at t
  have e : Y.X b.s (A+B) = Y.X b.l A * Y.X b.r B := t.src
  have i : (Y').mul b.l b.r A B = ((diag U C).ob (Y.X b.s (A+B))).id :=
    (congrArg (diag U C).arr (hs.strict hA hB)).trans ((diag U C).arr_idT _)
  refine ⟨i, ?_⟩
  rw [i,e,(diag U C).ob_mulT]
  rfl

theorem plain_split [C.Linear KB]
    {S m n} (sp : Spectator (T := T) b.l b.r (Y') S m n)
    {A B H u} (hA : (D b.l).Valid A) (hB : (D b.r).Valid B)
    (hH : (D b.l).Valid H) (hu : u ∈ T.H H) :
    n H (A+B) u = m H A u * ((Y').X b.r B).id := by
  have h : (D b.s).Valid (A+B) := (hA.mono b.left).add (hB.mono b.right)
  have e' : (n H (A+B) u).src = S * (Y').X b.s (A+B) := (sp.long.laws.on h hH hu).src
  have e := sp.split hA hB hH hu
  rw [(mul_strict hs hA hB).1, (mul_strict hs (hA.add hH) hB).2,
    ← Ob.id_mul, ← Ob.id_mul, ← mul_assoc,
    Arr.comp_id e', Arr.id_comp] at e
  · exact e.symm
  · rw [Arr.tgt_mul, Ob.tgt_id, (sp.short.laws.on hA hH hu).tgt]
    rfl

variable [F.Total] [F.PP] [F.LengthPreserving] {S : ι → C.Ob}
local notation "UF" => UP.map U (fun _ => F)
local notation "t" => tensor (ob U S) (TensorWalls.wall (Y') b.s)

theorem agree_ultra (hS : Fits U S) :
    ((t).map (UF)).Agree (D b.s) (ultraWall U (fun i => z (S i))) where
  X {A} hA := by
    change (UF).ob (ob U S * (diag U C).ob (Y.X b.s A)) = _
    have f := Fits.const U (Y.X b.s A)
    rw [diag_ob, ← ob_mul hS f, map_ob _ (hS.mul f)]
    exact ob_congr (.of_forall fun _ => hs.ob _ hA)
  d {A p} hA hp := by
    change (UF).arr ((ob U S).id * (diag U C).arr (Y.d b.s p A)) = _
    have f := FitsArr.const U (Y.d b.s p A)
    rw [diag_arr, ← arr_id hS, ← arr_mul hS.id f, map_arr _ (hS.id.mul f)]
    exact arr_congr (.of_forall fun _ => hs.wall _ hp hA)

variable [C.Linear KB] [F.Linear KB]

theorem marked_ultra (hS : Fits U S)
    {m n} (sp : Spectator (T := T) b.l b.r (Y') (ob U S) m n) :
    UltraMarkedOn U b.s (fun i => z (S i)) b.grades b.domain (fun _ => True) (n.map (UF)) := by
  have ty : (t).Typed (D b.s) := by
    have ht := (hs.std.std b.sub).laws.typed.map (diag U C)
    exact ht.map (ob U S).tensorLeft
  have e := acts_of_agree
    ⟨sp.long.laws.map (UF) (WallDom.rat_closed _) b.closed ty,
      sp.long.linear.map (UF), sp.long.cover.map (UF)⟩ (agree_ultra hs hS)
  refine ⟨e.laws, e.linear, e.cover, ?_⟩
  rintro _ H f v _ (hH : (D b.l).Valid H) hf _ ⟨hv,A,B,hA,hB,rfl⟩ j w g u _
  rw [MarkMap.map_apply, plain_split hs sp hA hB hH hf, add_right_comm A B H]
  obtain ⟨η, im⟩ := hs.reads hB hv j w g u
  have mv := (moves_map U (W.gv P (.slot j w))).comp
    ((moves_map U F).comp (moves_right U (Y.X b.r B)))
  let X A' i := S i * Y.X b.l A'
  have ci {A'} (ha : (D b.l).Valid A') :
      cut U (fun i => (η.app (X A' i)).im) =
        ultraCut U (fun i => z (S i)) (A'+B) j w v g u :=
    cut_congr (.of_forall fun _ => im ha _)
  have x (a) : ob U (X a) = ob U S * (Y').X b.l a :=
    ob_mul hS (.const ..)
  have on : m H A f :ₒ ob U (X A) ⟶ ob U (X (A+H)) := by
    rw [x,x]
    exact sp.short.laws.on hA hH hf
  have fit (a) : Fits U (X a) := hS.mul (.const ..)
  rw [← ci hA, ← ci (hA.add hH)]
  exact mv.send_im η (fit _) (fit _) on

theorem promoted [C.Biexact] (has : HasSpectator T b.l b.r Y) (fac : Facility W P ctrl) :
    ∃ q' m, PacketRF.Basic (W := W) (P := P) q' b.s 1 ∧ b.Hybrid (T := T) q' m ∧
      ∀ r : PRTest E, r.Valid b.s → q'.price b.s r ≤ q.price b.s r := by
  obtain ⟨U, free, X, m, n, sp⟩ := has
  obtain ⟨S,hS,rfl⟩ := ob_lift X
  obtain ⟨mach,h⟩ := fac.simple U
  have lim : Tendsto (fun i => (S i).rk) U (𝓝 1) := sp.rk ▸ ob_rk hS
  let a i := z (S i)
  have ev {r : PRTest E} {x} (hr : r.Valid b.s) (hx : q.price b.s r < x) :
      ∀ᶠ i in U, (a i).price b.s r ≤ x :=
    ((lim.mul_const (q.price b.s r)).eventually
      (ge_mem_nhds (by simpa using hx))).mono
      (fun _ hi => (hs.price _ hr).le.trans hi)
  have hc : Controlled ctrl U b.s a (fun i => (S i).rk) 1 :=
    ⟨.of_forall (fun _ => hs.basic _), lim,
      fun r hr => ⟨_, ev (ctrl.valid hr) (lt_add_one _)⟩⟩
  have marked := h.send_marker hc b.closed (.all ..) (marked_ultra hs hS sp)
  exact ⟨_,_, (h.result hc).basic, marked, fun _ hr =>
    le_of_forall_gt_imp_ge_of_dense (fun _ hx => (h.result hc).price hr (ev hr hx))⟩

end

public theorem promotion
    [Supplier] [UPTheory] [C05.Coupling] [First] [MachineTheory] : Promotion where
  promote := by
    intro T _ _ W _ _ _ _ _ _ P _ E D₀ b good sep
    obtain ⟨_,fac⟩ := MachineTheory.facility W P E good
    obtain ⟨M,s⟩ := Supplier.supply b good sep
    refine ⟨M, fun d valid extreme => ?_⟩
    obtain ⟨C, _,_,_, _,_,_,_, _,_, Y,F, _,_,_,_, z,hsep,hs⟩ := s d valid extreme
    obtain ⟨_, -, _, ext⟩ := C05.Coupling.extension T hsep hs.std hs.triangle
      b.z_sub b.sub b.z_disj b.two b.z_color (b.infinite.mono fun _ h => ⟨h,h⟩)
    have p : Pairable b.z b.l :=
      ⟨b.z_disj.mono_right b.left, b.z_card,
        fun _ _ hi hj => (b.z_color _ hi).trans (b.color_eq _ (b.left hj)).symm⟩
    exact promoted hs (First.transfer p (b.z_disj.mono_right b.right)
      b.disj b.sub hs.std ext) fac

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
