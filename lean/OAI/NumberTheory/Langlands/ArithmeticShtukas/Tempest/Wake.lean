module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Rain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Gust.Redirect

/-!
# Replay

The angle-wise wake of a chamber. Replay into years of the same
width (width equality is needed only frequently enough). The
vane is defined whether or not the supplied repercussion
parameter reaches the angle frame.

Also proves an echo guard criterion with bank target; doesn't
need any completeness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter WireSys Diagonal
open scoped Ac Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
    {I : Type} {U : UFrame I} {d : ℝ}

section

variable {A : Cloud} {P : I → Cloud}

theorem guards_wake (e : A.Emb (U.brew P)) (hd : 0 < d) {r s} {t}
    (le : t ≤ U.cls s) (h : e.Carries r t) (hs : (U.brew P).S.Bank (U.cls s)) :
    (echo e hd).Guards U r s := by
  intro X p hp
  have a : ((U.brew P).R.storageSb d (e.F X)).Supports t (e.sub p) :=
    h.supportsSb_sub hp
  obtain ⟨t,ht,hl,he⟩ := (a.mono le).shrink
  obtain ⟨m,hm,hm',-⟩ := hs.fresh ht
  rw [sup_eq_right.mpr hl] at hm'
  obtain ⟨m,rfl⟩ := U.cls_surjective m
  obtain ⟨q,hq⟩ := U.bsub_surjective _ d _ (e.sub p)
  refine ⟨fun i => (P i).R.moveSb (m i) (q i),?_,?_⟩
  · change U.bsub _ _ _ _ = e.sub p
    rw [U.bsub_move, hq]
    exact he.fix hm
  · have hl : ∀ᶠ i in U.f, (P i).S.act (m i) ⊤ ≤ s i := by
      change ((U.store (fun i => (P i).S)).act (U.cls m) ⊤ ≤ U.cls s) at hm'
      ultra at hm'
      exact hm'
    exact hl.mono fun i hi => (((P i).R.storageSb _ _).supports_move _ (q i)).mono hi

variable {q : I → ℝ} {hq : ∀ i, 0 < q i}

theorem guards_wave (e : A.Emb (U.brew (fun i => (P i).scale (q i) (hq i))))
    (hd : 0 < d) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ᶠ i in U.f, w i = q i * d)
    {r t s} (le : t ≤ U.cls s) (hc : e.Carries r t)
    (hb : (U.store (fun i => (P i).S)).Bank (U.cls s)) :
    (shortwave hd e hw).Guards U r s := by
  refine Gust.guards_castWith (valid_echo ..) (Gauge.good_id _)
    (h.mono fun i hi => (good_scaleGauge _ _ _ hi).pull _)
    (guards_wake _ _ le hc hb)

end

def slosh (A : Cloud) {d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    Gauge (radio A hd) (radio A hd') :=
  ⟨shiftCut _⟩

omit [Serre.Available] [Brew] in
theorem slosh_good (A : Cloud) {d' : ℝ} (hd : 0 < d) (hd' : 0 < d') (h : d = d') :
    (slosh A hd hd').Good := by
  subst d'
  have : slosh A hd hd = Gauge.id _ := by
    unfold slosh Gauge.id
    exact congrArg (@Gauge.mk _ _ _ (radio A hd) (radio A hd))
      (funext fun _ => funext fun _ => shiftCut_self _)
  rw [this]
  apply Gauge.good_id

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
    {G H : Stock K S} {s : Stage σ S} (g : Sky s G H)
    (hd : 0 < d) (U : UFrame I) (ζ : I → s.I)
    {w : I → ℝ} (hw : ∀ i, 0 < w i)

@[instance_reducible]
def wakeSlot (i : s.I) : Slot s.root s.root where
  z := address s i
  sq := {
    toAI := AI.refl s.root.toAF
    mul X Y := by
      change (aid _ ≫ₐ aid _) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ aid _
      simp
    unit := by
      change (aid _ ≫ₐ aid _) ≫ₐ aid _ = aid _
      simp
  }

@[instance_reducible]
def replay : Vane s.root s.root (radio s.D hd) (foils s hw) where
  slot i := wakeSlot (ζ i)
  gust := ((sight g hd).redirect U ζ).castWith (.id _) (fun i => (slosh _ (hw i) hd).pull _)

variable {g hd U ζ hw}
  (ha : Tendsto ζ U.f s.U.f)
include ha

theorem replay_line {X} {p} {q : ∀ _ : s.I, Sb (s.D.W.eval d (s.root X))}
    (hq : g.exp.ex.Echoes (X := s.root X) p q)
    {r : ∀ i, Sb (s.D.W.eval (w i) (s.root X))}
    (hr : ∀ᶠ i in U.f, shiftCut d (r i) = q (ζ i)) :
    (replay g hd U ζ hw).Line (X := X) p r := by
  unfold Vane.Line
  change (replay ..).gust.rel p (fun i => (foils s hw i).sys.pre (aid _) _)
  simp_rw [PP.pre_aid]
  exact ((sight g hd).valid_redirect ha (valid_sight g hd)).congr
    ((sight g hd).redirect_rel U ζ hq) (hr.mono fun _ e => e.symm)

variable (he : ∀ᶠ i in U.f, w i = d) {t : Tie G H} (hg : g.Laws t)
include he hg

theorem replay_fresh :
    (replay g hd U ζ hw).Fresh U S (plot s) (plot s) := by
  have hv := (sight g hd).valid_redirect ha (valid_sight g hd)
  constructor
  · exact Gust.valid_castWith hv (Gauge.good_id _)
      (he.mono fun i hi => (slosh_good _ (hw i) hd hi).pull _)
  · intro r hr
    apply Gust.guards_castWith hv (Gauge.good_id _)
      (he.mono fun i hi => (slosh_good _ (hw i) hd hi).pull _)
    have guard : (sight g hd).Guards s.U (plot s r) (fun _ => plot s r) :=
      guards_wake _ _ le_rfl (hg.carries (fun _ => r))
        ((s.U.store_bank ..).mpr (.of_forall fun _ =>
          (s.U.store_bank ..).mpr (.of_forall fun _ => hr)))
    exact fun {_} p => (sight g hd).guards_redirect ha guard p

theorem replay_cut {X} (p : Sb (G.F X)) :
    (replay g hd U ζ hw).Line (X := X) (g.w.cut d p)
      (fun i => g.w.cut (w i) p) := by
  apply replay_line ha (show g.exp.ex.Echoes _ (fun _ => _) from (hg.expand_cut d p).symm)
  filter_upwards [he] with i hi
  rw [hi,shiftCut_self]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
