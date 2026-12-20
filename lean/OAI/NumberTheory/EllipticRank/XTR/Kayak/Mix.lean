module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Spread
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Freeze

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

/-- With S = deck, inputs are used only on deck; freeze other columns into copy index. -/
@[internal] def splice (S : Mask) : (Vertex ×ᵢ World) ⟶ᵢ World :=
  ★(fun z => (fun r i => if i ∈ S then z.1 r i else z.2.1 r i, z.2.2))

open scoped Classical

theorem sp_balanced (S) : Balanced (splice S) := by
  standardize
  refine ⟨_, ( Function.Involutive.toPerm (fun z : (_ → _ → Bool) × (_ → _ → Bool) × (_ → _ → Bool) =>
    ((fun r i => if i ∈ S then z.2.1 r i else z.1 r i),
     (fun r i => if i ∈ S then z.1 r i else z.2.1 r i, z.2.2))) (by
      intro; ext r i <;> by_cases m : i ∈ S <;> simp [m])).trans (Equiv.prodComm ..), by intro; rfl⟩

abbrev Cube (V : C.Obj) := Mask → Vertex → V.Flag

/-- Short reading with suffix. -/
def shortRead (Y : Run V) (S : Mask) (i : Time) (w b) :=
  Y (hval i) w (S ∪ road (hval i+1) w b)

@[legal] theorem legal_shortRead : Legal (@shortRead G κ C) := by unfold shortRead; legal

def compatible (p : HPerm Vertex) :=
  ∀ x z, splice deck (ipair (p x) z) = act p (splice deck (ipair x z))

/-- Approximate short readings by a cube on a stack, in normalized
pair statistics. Keep exact input dependence. -/
structure Print (Y : Run V) (r : G.R) (W : C.Obj) (Z : Cube W) : Prop where
  stack : Stack V W
  big : 1 ≤ W.dim
  mass : ledgerD.Mod W.dim.val
  legal : Legal Z
  unit : ∀ S x, (Z S x).Within 0 1
  reads : ∀ S x x', (∀ r i, i ∈ S → x r i = x' r i) → Z S x = Z S x'
  pair (S T) (p : HPerm Vertex) (c : compatible p) :
    |d2 (Z S) (fun x => Z T (p x)) / W.dim -
      ravg (fun i => ravg fun w => ravg fun b =>
        d2 (shortRead Y S i w b) (fun z => shortRead Y T i w b (act p z)))| ≤ dust r

namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

theorem vp (S x x') (c : ∀ r i, i ∈ S → x r i = x' r i)
    (j : Time) (w b z) :
    shortRead Y S j w b (splice deck (ipair x z)) =
    shortRead Y S j w b (splice deck (ipair x' z)) := by
  let u y := ifst (splice deck (ipair y z))
  have e y : splice deck (ipair y z) = ipair (u y) (isnd z) := by
    unfold u; standardize; rfl
  rw [e,e]
  apply h.reads
  intro row i m
  have k : i ∈ deck → x row i = x' row i := by
    intro d; apply c
    rcases HFinset.mem_union.mp (m d) with a|a
    · exact a
    · exact ((clear_road (by standardize; omega) a).1 d).elim
  unfold u; standardize with k; dsimp; split <;> simp_all

abbrev Take := Time ×ᵢ Stream ×ᵢ Flip

theorem render : ∃ W Z, Print Y r W Z := by
  have ly : Legal Y := h.legal
  let read (t : Take) S := shortRead Y S (ifst t) (ifst (isnd t)) (isnd (isnd t))
  let F (a : Mask ×ᵢ Vertex) (z : Take ×ᵢ World) :=
    read (ifst z) (ifst a) (splice deck (ipair (isnd a) (isnd z)))
  have lf : Legal F := by legal
  have m : ledgerD.Mod (dust r).val⁻¹ := by
    have p := h.charge.pays; have c := h.charge.coarse
    unfold dust
    unfold ledgerD at *
    rtrop only [p,c]
  obtain ⟨W,Z,w,n,u,lz,z,k,d⟩ :=
    freeze h.charge.coarse h.charge.dim F lf (fun _ _ => h.unit ..) (dust r) h.dust_pos m
  refine ⟨W,fun S x => Z (ipair S x), w,n,u,by legal,fun _ _ => z _, ?_, ?_⟩
  · intro S x y c; apply k
    funext z; unfold F read; simpa using
      h.vp S x y c (ifst (ifst z)) (ifst (isnd (ifst z))) (isnd (isnd (ifst z))) (isnd z)
  intro S T p c
  unfold d2
  let f (t : Take) z := e (read t S z) (read t T (act p z))
  have lf' : Legal f := by legal
  have eq : ravg (fun x => ravg fun z =>
      e (F (ipair S x) z) (F (ipair T (p x)) z)) =
      ravg fun i => ravg fun w => ravg fun b =>
      ravg fun z => e (shortRead Y S i w b z) (shortRead Y T i w b (act p z)) := by
    trans ravg (fun x => ravg fun t => ravg fun z => f t (splice deck (ipair x z)))
    · congr 1; funext; rw [ravg_pair _]
      unfold F f; unfold compatible at c; simp [c]
    trans ravg (fun t => ravg (f t))
    · rw [ravg_swap _]
      congr 1; funext t; exact ((sp_balanced deck).into (f t)).symm
    rw [ravg_pair _]; congr 1; funext
    rw [ravg_pair _]
    simp [f,read]
  rw [← eq, abs_le]
  constructor
  · focus_sum; intro; exact (abs_le.mp (d _ _)).1
  · focus_sum; intro; exact (abs_le.mp (d _ _)).2
