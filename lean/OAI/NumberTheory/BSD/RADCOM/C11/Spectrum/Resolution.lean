module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Single
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.PencilTree
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferEI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Charges
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic

/-!
# Resolution theorem for scalar spectrum

Each scalar degree on flats admits a real spectral label.

To apply the abstract splitting machine we realize the four signs
at any interval: use the two-column pencil tree on an interval scene;
single-column optima give exposure for each sign; grading gives the
joint energy constraint.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Energy Sheet OAI.NumberTheory.HeckeWeil.AR C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Scene S β I}

open OAI.NumberTheory.ShaFiniteness Split

private def prodIso {ι : Type*} [Fintype ι] {L : ι → Type*} {M : ι → Type*}
    [∀ i, RankLat (L i)] [∀ i, RankLat (M i)] (e : ∀ i, RIso (L i) (M i)) :
    RIso (RProd L) (RProd M) where
  toOrderIso :=
    { toFun x := WProd.mk fun i => e i (x i)
      invFun y := WProd.mk fun i => (e i).symm (y i)
      left_inv _ := WProd.ext fun i => (e i).toOrderIso.symm_apply_apply _
      right_inv _ := WProd.ext fun i => (e i).toOrderIso.apply_symm_apply _
      map_rel_iff' := forall_congr' fun i => (e i).toOrderIso.le_iff_le }
  len_eq x := by
    rw [WProd.len_eq, WProd.len_eq]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ((e i).len_eq _)

private def iso {U V : C.Ob} (t : V = U) : RIso U.Lat V.Lat where
  toOrderIso :=
    { toFun x := ⟨x.val,t.symm ▸ x.property⟩
      invFun y := ⟨y.val,t ▸ y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  len_eq _ := rfl

variable {L : Type*} [RankLat L]

omit [C.Ab] [C.Linear KB] in
private theorem score {W : C.Ob} (e : RIso L W.Lat) (d : Deg C.Cut ℝ) (x : L) (r t y) :
    ((d.comap fun z => (e z).val).charge (indic x) r).score t y =
      prize d (e x) r t (e y) := by
  have len (z : L) : len (e z).val = len z := e.len_eq z
  unfold prize Deg.score
  rw [Deg.deg_charge, pair_indic, smul_eq_mul, ← len (x ⊓ y), len y, e.toOrderIso.map_inf]
  change (d.deg (e y) + OAI.NumberTheory.HeckeWeil.AR.len ((e x).val ⊓ (e y).val) * r) - _ = _
  ring

namespace Scene

variable [MassTheorem] [SingleTheorem]
variable (h : D.Centered)
variable {l : Lens I} {a : Channel I} {b : Deg L ℝ}
variable (e : RIso L D.W.Lat) (same : b.Same ((D.scalar l a).comap e))

include h same

private theorem exposed (B : BiDir) (i V) :
    Exposed b (((D.lens l B.z).D (D.line (B.pureLine (signed a i) V))).comap
      fun z => (e z).val) i := by
  have reg (x) : b.Reg x ↔ D.Flat (e x) := same.iff x
  constructor
  · intro x hx
    exact (D.reg_line _).mpr ((reg x).mp hx).reg
  · intro x hx
    rw [same.eq hx]
    exact ((reg x).mp hx).signed_lens l a B i V
  · intro x r hx hr t
    obtain ⟨y,hy,opt⟩ := SingleTheorem.optimum h l B (signed a i) V ((reg x).mp hx) hr t
    obtain ⟨w,eq⟩ := e.toOrderIso.surjective ⟨y,hy.le⟩
    have eq' : (e w).val = y := congrArg Subtype.val eq
    refine ⟨w,(reg w).mpr (eq'.symm ▸ hy), ?_⟩
    intro z hz
    rw [score,score,eq']
    exact opt _ ((D.reg_line (B.pureLine (signed a i) V)).mp hz)

variable [HiddenEI]

private theorem four (B : BiDir) : Four b := by
  let q := probePhase l.x
  let c := D.c.phase q
  let F := D.leaf B a
  have ok (i) : S.Ok (F i) := D.ok_line _
  let g (i) : RIso L (S.η (F i)).Lat := e.trans (iso (D.eta_line _))
  let d (i) := (c.lat (F i)).comap (g i)
  have t (i) := Deg.Transfer.comap_iso (c.lat (F i)) (g i)
  refine ⟨_,_,d, l.test β B.z, l.test β B.w,
    ?_, l.nonneg β B.z, l.nonneg β B.w, ?_, ?_, ?_⟩
  · intro i
    have k := (D.setup q).law
    exact (t i).eBase.mp
      { bot := k.bot (ok i)
        deg_bot := k.deg_bot (ok i)
        sup := k.sup
        inf := k.inf
        supermod := k.supermod
        top := k.full (ok i) }
  · exact fun i => exposed h e same B i.1 (signed a i.2)
  · intro i
    have p := exposed h e same B.swap i.2 (signed a i.1)
    rw [BiDir.swap_pureLine] at p
    exact p
  · intro small
    refine ((Deg.Transfer.comap_iso (c.latProd F) (prodIso g)).eiGood 0).mp ?_
    rw [smul_zero]
    exact D.tree_good q h B a _ (l.pd β B)
      (fun i => ((t i).test _).small.mpr (small i))

omit same

public theorem Centered.resolution [StrongTheory] [Split.Theorem] (l : Lens I) (a : Channel I) :
    ∃ J, Resolution (D.scalar l a) J := by
  refine Split.Theorem.resolve (h.scalar_regular l a) ?_
  intro x y _ hx hy
  obtain ⟨E,f,hE,len,t⟩ := h.interval l a (x := x) (y := y) hx hy
  exact four hE ⟨f,len⟩ (l := l) (a := a) t BiDir.std

end Scene
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
