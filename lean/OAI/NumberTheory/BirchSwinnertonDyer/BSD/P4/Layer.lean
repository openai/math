module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Bank.Overtone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DiskTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeriodRuleImpl

/-!
# Returning to the edge ring

In an aligned comparison we use a pair of matching semistable
bases. Specialize the band theorem:
* the boundary equation says the continued transport is the
  Laurent transport;
* with this bound established, any pole clearing of the latter
  therefore satisfies the full interior equation too;
* in particular, get both jet and crystalline column identities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open BSD.Common.Hodge BSD.P3 Disk Function
open scoped _root_.Matrix

variable {p : Nat.Primes} {h : EdgeProfile p}
    {S : Type} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : LocalRep p ι}

namespace Disk.Bank
variable (l : Bank h)

/-! ## Embedding the Laurent ring -/

def punct : h.Punct →+* l.u.horizon.B :=
  IsLocalization.Away.lift h.X (g := l.u.horizon.of) l.u.horizon.unit_w

lemma punct_of (r) : l.punct (h.toPunct r) = l.u.horizon.of r :=
  IsLocalization.Away.lift_eq h.X l.u.horizon.unit_w _

lemma punct_exactP : ExactP p l.punct :=
  l.u.horizon.exactP.away h.X _ (RingHom.ext l.punct_of)

def laurent : h.Laurent →+* l.u.horizon.Hat :=
  PComp.lift p (l.u.horizon.toHat.comp l.punct)

lemma laurent_punct (b) :
    l.laurent (PComp.of p b) = l.u.horizon.toHat (l.punct b) :=
  PComp.lift_of ..

lemma laurent_of (a) :
    l.laurent (h.toLaurent a) = l.u.horizon.toHat (l.u.horizon.of a) := by
  rw [← h.of_toPunct, laurent_punct, punct_of]

lemma laurent_injective : Injective l.laurent :=
  (l.punct_exactP.comp .completion).lift.inj

lemma detect_laurent {a b : h.Laurent}
    (e : ∀ {S : Type} [CommRing S] [IsLocalRing S] [IsAdicComplete (pIdeal p S) S],
      IsRegular (p:S) → ∀ f : l.u.horizon.Hat →+* S,
      f (l.laurent a) = f (l.laurent b)) :
    a = b := by
  apply l.laurent_injective
  rw [← sub_eq_zero]
  apply pHaus p
  intro n
  refine dvd_by_local l.u.horizon.hat_regular _ _ ?_
  intro S _ _ _ hs f
  rw [map_sub, e hs f, sub_self]
  exact dvd_zero _

def duet (X : LocalRep p ι) : X.Duet l.u :=
  ⟨l.labels, l.shift, .inr l.true_log⟩

lemma laurent_mer (o : Dir) :
    l.laurent.comp (o.dest h.xMer h.yMer) =
      l.u.horizon.toHat.comp (l.u.mer o) :=
  Mer.ringHom_ext fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, Band.mer_of]
    cases o
    · rw [Dir.dest_toX, h.xMer_of, laurent_of]; rfl
    · rw [Dir.dest_toY, h.yMer_of, laurent_of]; rfl

lemma laurent_act (X : LocalRep p ι) (o : Dir)
    [IsHausdorff (pIdeal p S) S] (f : l.u.horizon.Hat →+* S)
    {g : WeilGroup p} (hf : h.Focused ((f.comp l.laurent).comp (PComp.of p)) g) :
    (o.mat (X.maskAct h)).map (f.comp l.laurent) =
      ((MatRep.Duet.actionSeq X l.u (WeilGroup.gal g) o).map (f.comp l.u.horizon.toHat)).val := by
  rw [MatRep.mat_maskAct]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.map_apply, h.focused_maskCont _ hf,
    ← AlgHom.commutes h.toLaurent, ← AlgHom.commutes h.x, RingHom.comp_apply, laurent_of,
    MatRep.contAct_apply]
  cases o <;> rfl

end Disk.Bank

namespace MatRep

lemma nil_face (f : h.R →+* S) (hz : IsNilpotent (f h.X)) (o : Dir) :
    IsNilpotent ((f.comp (o.dest h.x.toRingHom h.y.toRingHom)) (AInf.z p)) := by
  cases o
  · exact hz
  · obtain ⟨n, d⟩ := h.X_dvd_pow_Y
    have : IsNilpotent (f (h.Y^n)) :=
      (nilradical S).mem_of_dvd (map_dvd f d) hz
    rw [map_pow] at this
    exact this.of_pow

namespace Duet.Scene
variable {l : Bank h} (e : (l.duet X).Scene)

abbrev Clear := X.IsClear h e.o (e.o.dest e.dst.B e.src.B) (e.o.src e.dst.B e.src.B)

abbrev crs :=
  e.o.mat (X.transport h (e.o.dest e.dst.B e.src.B) (e.o.src e.dst.B e.src.B))

lemma crs_apply :
    e.crs =
      (e.dst.B.map (e.o.dest h.xMer h.yMer)).inv * e.o.mat (X.maskAct h) *
      (e.src.B.map (e.o.rev.dest h.xMer h.yMer)).val := by
  rw [crs, mat_transport]
  cases e.o <;> rfl

lemma graph_edge [IsHausdorff (pIdeal p S) S] (f : l.u.horizon.Hat →+* S)
    {g : WeilGroup p} (hf : h.Focused ((f.comp l.laurent).comp (PComp.of p)) g) :
    e.crs.map (f.comp l.laurent) =
      ((e.graph (WeilGroup.gal g)).map (f.comp l.u.horizon.toHat)).val := by
  rw [crs_apply, Matrix.map_mul, Matrix.map_mul, l.laurent_act X e.o f hf,
    ← MIso.inv_map, ← MIso.val_map (e.src.B.map _),
    MIso.map_map, MIso.map_map e.src.B]
  rw [graph, MIso.map_mul, MIso.map_mul, MIso.map_symm,
    RingHom.comp_assoc, RingHom.comp_assoc, l.laurent_mer, l.laurent_mer]
  rfl

lemma clear_of_answers {w P} (ans : e.Answers w P) : e.Clear w P := by
  change _ = _ • e.crs
  refine Matrix.ext fun i j => l.detect_laurent ?_
  intro S _ _ _ hs f
  obtain ⟨g, hg⟩ := h.exists_focused ((f.comp l.laurent).comp (PComp.of p))
  have near : l.u.Near (l.u.shadow (f.comp l.u.horizon.toHat)) (WeilGroup.gal g) := by
    refine l.near hg _ ?_
    intro t ut nt
    rw [RingHom.comp_apply, RingHom.comp_apply, l.laurent_punct, l.punct_of] at ut
    exact nt ut
  have eq := ans hs _ near ⟨g, hg.1, rfl⟩
  rw [← e.graph_edge f hg] at eq
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul,
    l.laurent_of, l.laurent_of]
  exact congrArg (· i j) eq

/-- Edge transport, on matching branches. -/
theorem clear_and_whole {r : ℚ≥0} (hr : h.height 0 < r ∨ X.IsCris) :
    ∃ P, e.Clear (l.w r) P ∧ e.Whole (l.w r) P := by
  have a : (l.duet X).Anchor (l.w r) := by
    rcases hr with lt | cr
    · exact .inr ⟨Cut.least p e.dst.i, l.access _, l.pole_shift _ lt⟩
    · exact .inl cr
  obtain ⟨P,h,b⟩ := e.solve a
  exact ⟨P,e.clear_of_answers b,h⟩

variable {w : h.R} {P : Matrix ι ι h.R} (cl : e.Clear w P)
include cl

/-- The interior equation therefore holds for *any* integral
presentation of a multiple of Laurent transport. -/
lemma whole_clear : e.Whole w P := by
  obtain ⟨r, hr⟩ := Bank.width h
  obtain ⟨Q, q, m⟩ := e.clear_and_whole (.inl hr)
  intro c a
  have u : IsUnit (l.u.hole c (l.w r)) := by
    rw [← l.hole_of]
    exact (l.unit_Z .toX r).map _
  apply cancel_scale u.isRegular
  rw [← map_scale, IsClear.cross cl q, map_scale, m a, smul_comm]

lemma on_jet {i : ℤ} (lt : i < e.src.i)
    {f : h.R →+* S} {x y : BDRPlus p →+* S} (test : h.LegTest i i f x y)
    (v : DR (base p) X.V) :
    P.map f *ᵥ (⇑(e.o.rev.dest x y) ∘ X.jet i e.src.B v)
      = f w • (⇑(e.o.dest x y) ∘ X.jet i e.dst.B v) := by
  have t := l.test_iff.mp test
  obtain ⟨b,_⟩ := e.dst.frame.isDR.exists_adapted
  have lp := lt.trans_le e.le
  let J (A : X.Desk) (hA : i < A.i) (o : Dir) :=
    (A.frame.jetIso hA b).map (o.dest x y)
  let z := x ∘ algebraMap ℚ_[p] _ ∘ b.repr v
  have leg (A) (hA) (o) :
      (J A hA o).inv *ᵥ (⇑(o.dest x y) ∘ X.jet i A.B v) = z := by
    rw [X.jet_repr _ _ b, ← A.frame.val_jetIso hA, across,
      ← MIso.val_map, Matrix.mulVec_mulVec]
    unfold J
    rw [MIso.inv_val, Matrix.one_mulVec]
    cases o
    · rfl
    · exact funext fun _ => t.rat _
  apply Matrix.mulVec_injective_of_isUnit (J e.dst lp e.o).isUnit_inv
  rw [Matrix.mulVec_smul, leg, Matrix.mulVec_mulVec]
  have j : (J e.dst lp e.o).inv * P.map f = f w • (J e.src lt e.o.rev).inv :=
    Whole.jet (e:=e) (e.whole_clear cl) lt t b
  rw [j, Matrix.smul_mulVec, leg]

lemma on_period (f : h.R →+* S) (hp : IsUnit (p:S)) (hz : IsNilpotent (f h.X))
    (v : X.DC) :
    P.map f *ᵥ X.period e.src.i e.src.B (f.comp (l.u.face e.o.rev)) v
      = f w • X.period e.dst.i e.dst.B (f.comp (l.u.face e.o)) v := by
  let c := Cut.least p e.src.i
  let a := l.access c
  obtain ⟨g, rfl⟩ := (l.u.visible_X c).thick.exists_extend (l.u.visible_X c).reg f hp hz
  have ev (A : X.Desk) (le : c.j ≤ A.i) (o : Dir) :
      g ∘ (a.pull o ∘ X.series c A.B v) =
        X.period A.i A.B ((g.comp (l.u.of c)).comp (l.u.face o)) v := by
    have q : (g.comp (a.pull o)).comp c.of = (g.comp (l.u.of c)).comp (l.u.face o) := RingHom.ext fun z =>
      congrArg g (a.pull_of o z)
    rw [← q]
    apply A.frame.eval_series le (g.comp (a.pull o))
    rw [q]; exact nil_face _ hz o
  rw [← ev e.src le_rfl, ← ev e.dst e.le, ← map_chain, ← across,
    Whole.series (e:=e) a (e.whole_clear cl) le_rfl]
  exact funext fun _ => map_mul g _ _

end Duet.Scene
end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
