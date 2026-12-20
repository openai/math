module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Clean
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Minimum
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Encode
public import OAI.NumberTheory.EllipticRank.XTR.FirstSpec

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

variable {I : NSA.Obj.{0}} {n : ℤˢ}
open BraidAux

theorem chart [shelf.Small I] (idc : V.IDC iterCap) (gap : G < H)
    (live : ¬ ledgerD.Tiny O.dim.val)
    {x : I → ℤˢ → V.Sector} (leg : Legal x) (mn : FitsZ ledgerD n)
    (r : ∀ i, v.Ready n (x i)) (c : ∀ i, v.clean (x i)) :
    ∃ tokens : V.Sector → Prop, tokens v.south ∧ (∀ i j, tokens (x i j)) ∧
      Nonempty (v.Plateau tokens) := by
  by_cases h : Nonempty I
  · let tile (p : I ×ᵢ ZSeg 0 (n+1)) := x (ifst p) (ZSeg.val (isnd p))
    have b : FitsZ shelf (n+1) :=
      (mn.add ⟨zero_le_one,by push_cast; trop⟩).mono (by unfold ledgerD; trop [shelf_cmp])
    have := b.seg
    have mem i j (l : 0 ≤ j) (u : j ≤ n+1) : x i j ∈ Set.range tile :=
      ⟨ipair i (ZSeg.mk j l u), by simp [tile]⟩
    obtain ⟨i⟩ := h
    have s := mem i _ b.nn le_rfl
    have t := mem i _ le_rfl b.nn
    rw [(r i).above (by linarith)] at s
    rw [(r i).below le_rfl] at t
    refine ⟨(· ∈ Set.range tile),s, fun i j => ?_,
      v.plateau idc gap live (by legal) (fun _ => c _ _) t s⟩
    rcases le_total j 0 with l | l
    · rw [(r i).below l]; exact t
    rcases le_total j (n+1) with u | u
    · exact mem i j l u
    rw [(r i).above (by linarith)]; exact s
  · let tile (b : Bit) := if b = off then v.south else v.north
    have s : v.south ∈ Set.range tile := ⟨off,ite_eq_left rfl⟩
    refine ⟨(· ∈ Set.range tile),s, fun i => (h ⟨i⟩).elim,
      v.plateau idc gap live (by legal) ?_
        ⟨on,ite_eq_right (by standardize; decide)⟩ s⟩
    intro b; unfold tile; split
    · exact v.tight_south
    · exact v.tight_north

theorem carry [shelf.Small I] (idc : V.IDC iterCap) (gap : G < H)
    (live : ¬ ledgerD.Tiny O.dim.val)
    {X : I → O.Flag} (leg : Legal X) (mn : FitsZ ledgerD n)
    {a : ℤˢ} (ma : H.Mod a) (b : ∀ i, (X i).ZOn a (a+n)) :
    ∃ (w : v.Window) (Y : I → w.obj.Flag), 0 < w.obj.dim ∧ Legal Y ∧
      (∀ i, (Y i).ZOn a (a+n)) ∧
      (∀ i t, w.Live ((Y i).cut t)) ∧
      ∀ T, locPrice ≤ T → T ≤ locTier → FlagTransfer T (Q 0) X Y := by
  have := Scale.Small.testable shelf I
  obtain ⟨x,lx,d⟩ := v.encode (mn.mono v.coarse) leg b
  obtain ⟨tokens,s,tx,⟨p⟩⟩ := v.chart idc gap live lx mn
    (fun i => (d i).ready) (fun i => (d i).clean)
  have step i : Flag.StepCuts (fun j => p.image (x i (j-a))) a (a+n) :=
    { anti := fun _ _ e => p.image_mono ((d i).ready.anti (by linarith))
      full := by rw [(d i).ready.below (by linarith),p.image_north]
      empty := fun _ _ => by rw [(d i).ready.above (by linarith),p.image_south] }
  have mb : H.Mod (a+n : ℤˢ) := by
    push_cast; trop only [v.coarse,v.fine,ma,mn.mod]
  let Y i := (step i).flag (by linarith [mn.nn]) ma mb (by legal)
  have ly : Legal Y := by legal
  refine ⟨p.window,Y,p.space_pos,ly,fun i => Flag.StepCuts.zOn _,
    fun i t => p.image_live ((d i).clean (hceil t-a)), ?_⟩
  let z (q : I × ℝˢ) := x q.1 (hceil q.2 - a)
  have seen q : lit X q = v.pass (z q) := by
    unfold z; rw [(d q.1).cut]
    simpa [lit] using ((b q.1).integral q.2).symm
  have tz q : tokens (z q) := tx _ _
  intro T l r
  constructor
  · intro q; unfold litLen; rw [seen]
    exact p.len_rule l r (tz q)
  · intro q u b b' c
    unfold litBad
    rw [seen,seen,seen,seen,seen]
    exact p.bad_rule l r s (tz _) (tz _) (tz _) (tz _) (tz _)

end OAI.NumberTheory.RankCircuits.XTR.Vertical

namespace OAI.NumberTheory.RankCircuits.XTR

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Vertical

theorem Equipped.carries {P : Recipient E} (h : Equipped O P) : Carries O P := by
  intro W hw live I inst b r nr mr X leg box
  obtain ⟨V,v,idc,good⟩ := h.focus hw
  have : shelf.Small I :=
    ⟨inst.finite, by
      have t : 0 ≤ (hcard I : ℝˢ) := by standardize; positivity
      trop only [shelf_cmp,b,t]⟩
  have m : FitsZ ledgerD r := ⟨nr,mr⟩
  have e : -r+(r+r) = r := by ring
  obtain ⟨w,Y,pos,ly,by',seen,flag⟩ := v.carry idc h.fine live leg (m.add m)
    (a := -r) (by push_cast; trop only [mr,h.coarse,h.fine]) (by rw [e]; exact box)
  rw [e] at by'
  exact ⟨_,_,Y,good w,pos,ly,by',seen,flag⟩

end OAI.NumberTheory.RankCircuits.XTR
