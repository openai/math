module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Forward
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ShowsEta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Charge

/-!
# Arithmetic displays by transport and coefficient maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 SharedCat
open scoped SharedCat.Cut
open scoped Kronecker
open BSD.Bound

/-- Arithmetic lift on the edge for some fee at x, in all backgrounds
(`Works` allows continued tensoring). -/
def Runs (E : Cut Seam) (α β : Wrd I) (M : Label α β) : Prop :=
  ∃ (P : Cut Pole) (f : WOp α β),
    S.Works (x := word α) (y := word β) (gate E) (fee P).val (fun _ => f) ∧
      ∀ ℓ g, f.mat ℓ g = M ℓ (g y / g x)

namespace Runs

variable {p : Nat.Primes} {E : Cut Seam} {α β γ δ : Wrd I} {M : Label α β}

private lemma traces (s : Tap) (c : E.val.Compact) {ps} {f : WOp α β}
    (hf : f.Admits s.sense ps) (hs : f.Single (.edge y x E))
    (mat : ∀ g, f.mat s.p g = M s.p (g y / g x)) :
    Traces E (reduceAt s M) (f.eval s.sense ps) := by
  intro A le m hm qs r hear
  rw [drop,hf.descend]
  have fit : (WZone.edge y x A).Fits (.edge y x E) :=
    ⟨0,WZone.edge_mono y x le⟩
  have z : s.sense.Restr [(edge s.p A)] qs := by simpa using hear
  refine (s.sense.accurate_zone (r := .edge y x A) ⟨yx,smaller c le⟩ z).display
    ((hf.res r).shows (hs.fits fit)) (hf.ready.wf.lit _) ?_
  rintro g ⟨t,h⟩
  rw [WOp.testMat,mat]
  exact hm ⟨t,g y / g x⟩ h

private lemma lift (c : E.val.Compact) {ps} (safe : Safe ps)
    {d : Cut T} {f : WOp α β}
    (hf : S.Has (x := word α) (y := word β) ps d.val (fun _ => f))
    (hs : f.Single (.edge y x E))
    (mat : ∀ ℓ g, f.mat ℓ g = M ℓ (g y / g x)) :
    Sees p E M safe d := by
  obtain ⟨g,rel⟩ := hf.lifts
  refine ⟨g.relax le_rfl,fun s _ => ?_⟩
  have le := Txn.fee_iff.mp (rel s).fee
  exact ⟨_,(rel s).relax le_rfl le (.eq ..),
    (traces s c (hf.admits s) hs (mat s.p)).relax le⟩

lemma publicity (h : Runs E α β M) (c : E.val.Compact) : Publicity p E M := by
  obtain ⟨P,_,hf,mat⟩ := h
  exact ⟨safe_edge c,P,lift c _ hf.has (hf.single ()) mat⟩

lemma id (α) (c : E.val.Compact) : Runs E α α (fun _ _ => 1) := by
  refine ⟨0,.id _,?_,fun _ _ => rfl⟩
  rw [map_zero]
  exact S.id (wf c) (valid α)

lemma comp {N : Label β γ} (h : Runs E α β M) (k : Runs E β γ N) :
    Runs E α γ (fun ℓ g => N ℓ g * M ℓ g) := by
  obtain ⟨P,f,hf,m⟩ := h
  obtain ⟨Q,g,hg,n⟩ := k
  refine ⟨P+Q,f.comp g,?_,fun _ _ => by rw [WOp.mat_comp,m,n]⟩
  rw [map_add]
  exact hf.comp hg

lemma tensor {N : Label γ δ} (h : Runs E α β M) (k : Runs E γ δ N) :
    Runs E (α*γ) (β*δ) (fun ℓ g => M ℓ g ⊗ₖ N ℓ g) := by
  obtain ⟨P,f,hf,m⟩ := h
  obtain ⟨Q,g,hg,n⟩ := k
  refine ⟨P+Q,f.tensor g,?_,fun _ _ => by rw [WOp.mat_tensor,m,n]⟩
  rw [map_add]
  exact hf.tensor hg

lemma geo (V W : WW Unit) (c : E.val.Compact) (a : ℝ)
    (e : Coeff.GeoMap V.coeff W.coeff) :
    Runs E (V.focus x a) (W.focus x a) (fun _ _ => e.matrix.castInt _) := by
  have h := Station.Basic.geo (S := S) V W x (Lin.const _ a) e
    (valid (V.focus x a)) (valid (W.focus x a))
  refine ⟨0,(WAtom.coeff _ _ e.matrix).op,?_,fun _ _ => rfl⟩
  rw [map_zero]
  exact h.of_glob (wf c)

/-! ## Transport of a positive word -/

-- The spoke-charge lemma already packages existence of payments for us.
private lemma as_spoke (c : E.val.Compact) :
    ∃ w : Spoke, w.Valid ∧ w.seam = E.val := by
  obtain ⟨L,c⟩ := c
  let w : Spoke := fun g =>
    { toFun := fun t => E.val ⟨t,g⟩
      nonneg' := fun _ => E.prop _
      smooth' := E.val.smooth.contDiff g
      compact' := .of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L))
        fun _ h => abs_le.mp (c _ h) }
  have h : w.Valid := by
    obtain ⟨F,l⟩ := E.val.level'
    refine ⟨F,fun {g g'} eq => ?_⟩
    ext t
    exact l (TimeType.ext rfl eq)
  exact ⟨w,h,Seam.ext (fun z => h.apply z)⟩

private lemma pay (c : E.val.Compact) (A : Primary) :
    ∃ P : Cut Pole, Pays A E.val false P.val := by
  obtain ⟨w,h,eq⟩ := as_spoke c
  rw [← eq]
  exact ⟨⟨_,(h.pays A).nonneg⟩,h.pays A⟩

private lemma bound (c : E.val.Compact) : ∃ L, ∀ z, E.val z ≤ L := by
  obtain ⟨w,h,eq⟩ := as_spoke c
  rw [← eq]
  obtain ⟨L,b⟩ := h.bound
  exact ⟨_,fun z => (h.apply z).le.trans ((le_abs_self _).trans (b _ _))⟩

private lemma cutoff (Z : Picture p) :
    ∃ a, Forward Z.E.val a a ∧ Forward Z.G.val.transpose a a := by
  obtain ⟨L,s⟩ := bound Z.e_compact
  obtain ⟨M,t⟩ := bound (E := revCut Z.G) Z.g_compact.transpose
  let a := max L M
  have le : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  refine ⟨a,fun z h => ⟨(s z).trans ((le_max_left ..).trans le),
      le_add_of_nonneg_right (Z.e_sign z h).le⟩,
    fun z h => ⟨(t z).trans ((le_max_right ..).trans le),
      le_add_of_nonneg_right ?_⟩⟩
  have hz : 0 < Z.G.val (z⁻¹) :=
    (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h
  exact neg_nonpos.mp (Z.g_sign _ hz).le

variable {a : ℝ}

private lemma letter_e (l : Letter) (pos : l.neg = false)
    (c : E.val.Compact) (fwd : Forward E.val a a) :
    Runs E (.ins l x a) (.ins l y a) (fun ℓ g => l.coeff.act ℓ g) := by
  obtain ⟨P,pays⟩ := pay c l.prim
  have f : l.Forward E.val a a := by simpa [Letter.Forward,pos]
  have h := Station.Transport.tranSign (S := S) l y x (fun _ => a) (fun _ => a)
    (here E) false (here P).val (wf c) (fun _ => f) (fun _ => pays)
    (valid (.ins l y a)) (valid (.ins l x a))
  exact ⟨P,.tranSign l y x a a E false P.val,h,fun _ _ => WOp.mat_tranSign ..⟩

private lemma letter_g (l : Letter) (pos : l.neg = false)
    (c : E.val.Compact) (fwd : Forward E.val.transpose a a) :
    Runs E (.ins l y a) (.ins l x a) (fun ℓ g => l.coeff.act ℓ g⁻¹) := by
  obtain ⟨P,pays⟩ := pay c l.prim
  have f : l.Forward E.val.transpose a a := by simpa [Letter.Forward,pos]
  have h := Station.Transport.tranSign (S := S) l x y (fun _ => a) (fun _ => a)
    (revCut (here E)) true (here P).val (wf c).rev (fun _ => f) (fun _ => pays.transpose)
    (valid (.ins l x a)) (valid (.ins l y a))
  exact ⟨P,.tranSign l x y a a (revCut E) true P.val,
    Station.Works.rev_iff.mp h,fun _ _ => by simp only [WOp.mat_tranSign,inv_div]⟩

private lemma cross (Z : Picture p)
    (e : Forward Z.E.val a a) (g : Forward Z.G.val.transpose a a)
    (W : WW Unit) (pos : W.All (fun l _ => l.neg = false)) :
    Runs Z.E (W.focus x a) (W.focus y a) (fun ℓ h => W.coeff.act ℓ h) ∧
    Runs Z.G (W.focus y a) (W.focus x a) (fun ℓ h => W.coeff.act ℓ h⁻¹) := by
  induction W with
  | base s => exact ⟨id (.base s) Z.e_compact,id (.base s) Z.g_compact⟩
  | atom l _ =>
    rw [WW.all_atom] at pos
    exact ⟨letter_e l pos Z.e_compact e,letter_g l pos Z.g_compact g⟩
  | mul _ _ i j =>
    rw [WW.all_mul] at pos
    exact ⟨(i pos.1).1.tensor (j pos.2).1,(i pos.1).2.tensor (j pos.2).2⟩

/-- Positive word: transport forward along E, backward along G,
at a common cutoff. -/
lemma moves (Z : Picture p)
    (W : WW Unit) (pos : W.All (fun l _ => l.neg = false)) :
    ∃ a : ℝ,
      Runs Z.E (W.focus x a) (W.focus y a) (fun ℓ h => W.coeff.act ℓ h) ∧
      Runs Z.G (W.focus y a) (W.focus x a) (fun ℓ h => W.coeff.act ℓ h⁻¹) := by
  obtain ⟨a,e,g⟩ := cutoff Z
  exact ⟨a,cross Z e g W pos⟩

end Runs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace
