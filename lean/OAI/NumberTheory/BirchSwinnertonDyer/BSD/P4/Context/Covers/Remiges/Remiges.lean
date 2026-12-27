module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Ampli
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.TasksAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize


@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers

open _root_.CategoryTheory CategoryTheory SharedCat P6 Motion Log P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Script _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tree

variable {C : Context} {s : Finset ℝ} {G : EdgeKit C.R.W.arch (Cab 0)}
variable {h : C.Covers G s} {I : Type} {u : I → ℝ}

namespace Remiges

/-- Batch splitting through the leaves. -/
def Splits (β : I → Type) [∀ i, Fintype (β i)] (X : (h.wx u).vpG (.clear _))
    (Y : (h.wx (u ∘ Sigma.fst (β := β))).vpG (.clear _)) : Prop :=
  ∃ (f : (h.reel u Sigma.fst).obj X ⟶ Y) (g : Y ⟶ (h.reel u Sigma.fst).obj X),
    ∀ i p, ∑ r, (f ≫ g).raw (⟨i,r⟩,p) = 𝟙 (X.raw (i,p))

lemma Splits.change {β : I → Type} [∀ i, Fintype (β i)] {X Y} (e : Splits (h := h) (u := u) β X Y)
    {X' Y'} (a : X' ⟶ X) (sa : IsSplitMono a) (b : Y ≅ Y') :
    Splits β X' Y' := by
  obtain ⟨f,g,t⟩ := e
  let F := h.reel u (Sigma.fst (β := β))
  let c := retraction a
  have w : (F.map a ≫ f ≫ b.hom) ≫ b.inv ≫ g ≫ F.map c =
      F.map a ≫ (f ≫ g) ≫ F.map c := by simp
  refine ⟨F.map a ≫ f ≫ b.hom, b.inv ≫ g ≫ F.map c, fun i p => ?_⟩
  rw [w]
  let z (r : β i) : X.raw (i,p) ⟶ X.raw (i,p) := (f ≫ g).raw (⟨i,r⟩,p)
  change ∑ r, a.raw (i,p) ≫ z r ≫ c.raw (i,p) = _
  have t : ∑ r, z r = 𝟙 _ := t i p
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, t, Category.id_comp]
  exact congrArg (fun x => x.raw (i,p)) (IsSplitMono.id a)

abbrev Cost := Motion.Place.cost

abbrev levels (i : Motion.Place) := height i.len⁻¹

lemma levels_lin : Lin Cost (fun i => levels i) :=
  height_lin ((Lin.refl Cost).exp.congr (fun i => i.inv_len.symm))

lemma copies_lt (i) : (2:ℝ)^(levels i) < 2 / i.len := by
  rw [div_eq_mul_inv]
  exact height_lt ((one_le_inv₀ i.len_pos).mpr i.len_le)

abbrev soil := Garden.stem levels

def wide (C : Context) : Ctrl Cost ℝ := by
  refine ⟨fun i => 2^(levels i) * (i.len * C.R.b), ?_⟩
  refine (ExpLin.const _ (2 * C.R.b)).of_le' fun i => ?_
  have hl := i.len_pos
  have hb := C.R.b_pos
  rw [← mul_assoc, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ i.len_pos).mp (copies_lt i)).le C.R.b_pos.le

lemma wide_ref (a : ↥s) : (reference C.R Cost s).width a ≤ wide C := by
  rw [width_ref]
  intro i
  have m : 1 ≤ 2^(levels i) * i.len :=
    (div_le_iff₀ i.len_pos).mp (by rw [one_div]; exact le_height _)
  change C.R.b ≤ 2^(levels i) * (i.len * C.R.b)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left C.R.b_pos.le m

abbrev tilt (w : Leaf levels) := w.1.dock

abbrev stone (C : Context) (s) :=
  baseline C.R (Cost ∘ soil) s tilt

lemma hollow : (unit h _).Roomy (stone C s) :=
  ⟨null_baseline _ _ _ _, fun a => by
    rw [fee_unit]
    intro i
    simp [stone]
    exact mul_nonneg i.1.len_pos.le C.R.b_pos.le⟩

abbrev target (h : C.Covers G s) := hollow (h := h) |>.token

abbrev home (h : C.Covers G s) := carrier h Cost

lemma equal {d} (r : (unit h Cost).Roomy d) (e : ∀ a, d.width a = wide C) (a : ↥s) :
    (Feather.feather a r levels).tipTwist.width a = (stone C s).width a := by
  ext i
  have t := Feather.excess a r levels i
  change (unit h _).excess _ a i = _ at t
  simp only [excess, fee_unit, sub_zero, e] at t
  refine t.trans (Eq.trans ?_ (width_baseline_apply C.R (Cost ∘ soil) s tilt a i).symm)
  exact mul_div_cancel_left₀ _ (by positivity)


lemma fly (h : C.Covers G s) (a : ↥s) (ha : ∀ i, i = a) :
    Splits (fun i => sprig (levels i)) (home h).obj (target h).obj := by
  obtain ⟨d,l,r,e⟩ := pad (roomy_unit (h := h)) (wide C) wide_ref
  let y := Feather.feather a r levels
  have m : 0 ≤ (stone C s).width a := by
    rw [← fee_unit (h := h) a]
    exact hollow.pays _
  obtain ⟨b⟩ := (grid_transfer (x := unit h _) y.more hollow ⟨_,m⟩ fee_unit
    (fun i => by rw [ha i]; exact equal r e a) (fun i => by rw [ha i])).iso
  obtain ⟨f,t⟩ := y.harvest r levels_lin
  have s : Splits (fun i => sprig (levels i)) r.token.obj y.more.token.obj := ⟨f,_,t⟩
  exact s.change _ (inc_split (home h) r.token l) b


/-- Cab zero means full placement. -/
lemma fixed_place (p : Cab 0) : p.val = Motion.Place.full := by
  have eq : p.val.logLen = 0 := by
    have := le_antisymm p.prop p.val.cost_nonneg
    exact neg_eq_zero.mp this
  apply Motion.Place.ext eq
  funext a
  have hp := p.val.upper a
  rw [eq,Real.exp_zero] at hp
  rw [Place.full_left]
  linarith [p.val.nonneg a]

lemma tm_stone (h : C.Covers G s) (k : I → ℝ → Dock) :
    h.tm u (baseline C.R u s k) = h.zone.anchor (mag u 0) (k ∘ Prod.fst) := by
  let S := Scale.cab u 0
  rw [tm_apply, Zone.anchor]
  apply congrArg LegTwist.plain
  erw [← reindex_baseline _ _ _ _ S.idx S.lin]
  apply Twist.ext_eval
  intro i
  simp [Scale.eval_tau,Scale.dock,fixed_place]
  exact add_zero _

lemma tm_home (h : C.Covers G s) :
    h.tm u (reference C.R u s) = .base (h.wx u).ref := by
  rw [← baseline_full, tm_stone]
  exact h.zone.anchor_full _

abbrev pin (r : Leaf levels × Cab 0) := Docking.plate r.1.1

variable (h)

lemma home_iso : Nonempty ((home h).pic ≅ vunit _) := by
  let i := ((Γ (h.zone.hearth _)).mapIso (eqToIso (tm_home (u := Cost) h)))
  exact ⟨(home h).pose.sendIso (h.ink Cost).unitRep i⟩

lemma target_iso : Nonempty ((target h).pic ≅ h.zone.image _ pin) := by
  let i := ((Γ (h.zone.hearth _)).mapIso (eqToIso (tm_stone (u := Cost ∘ soil) h tilt)))
  exact ⟨(target h).pose.sendIso (h.zone.pose _ pin) i⟩

lemma look {X Y} (e : Nonempty ((h.ink u).f.obj X ≅ Y)) :
    Nonempty (h.Look X Y) :=
  ⟨⟨(h.snap u X).iso ≪≫ (h.wx u).arch.forget.mapIso e.some⟩⟩

variable (β : I → Type)
variable {X : (h.wx u).vp} (q : h.Look X (vunit _))

abbrev wideLook :
    h.Look ((h.reel u (Sigma.fst (β := β))).obj X) (vunit _) :=
  q.pull (h.step Sigma.fst (.refl _)).archPass

variable [∀ i, Fintype (β i)]

lemma unity
    (f : (h.reel u (Sigma.fst (β := β))).obj X ⟶ (h.reel u Sigma.fst).obj X)
    (i p) (hf : ∑ r, f.raw (⟨i,r⟩,p) = 𝟙 (X.raw (i,p))) :
    ∑ r, ((wideLook h β q).send (wideLook h β q) ((h.wx _).album.map f)).mat
      (⟨i,r⟩,p) () () = 1 := by
  let e (r : β i) : X.raw (i,p) ⟶ X.raw (i,p) := f.raw (⟨i,r⟩,p)
  let b := Drum.bright C.R
  let k := h.wiring q (i,p)
  calc
    _ = ∑ r, (k.inv ≫ b.map (e r) ≫ k.hom).matrix () () :=
      Finset.sum_congr rfl fun r _ =>
        congrArg (fun a => a () ()) ((wideLook h β q).send_mat (wideLook h β q) ((h.wx _).album.map f) (⟨i,r⟩,p))
    _ = _ := by
      have E : ∑ r, e r = 𝟙 _ := hf
      rw [← Matrix.sum_apply,← Raw.matrix_sum,← Preadditive.comp_sum,← Preadditive.sum_comp,
        ← Functor.map_sum,E,CategoryTheory.Functor.map_id,Category.id_comp,k.inv_hom_id]
      rfl

include q in
lemma realize_burst {Y y} (s : Splits β X Y) (k : h.Look Y y) :
    ∃ (f : vunit _ ⟶ y) (g : y ⟶ vunit _), ∀ i p,
      ∑ r, (f ≫ g).mat (⟨i,r⟩,p) () () = 1 := by
  obtain ⟨f,g,t⟩ := s
  refine ⟨(wideLook h β q).send k ((h.wx _).album.map f),
    k.send (wideLook h β q) ((h.wx _).album.map g),fun i p => ?_⟩
  rw [← Arch.Snap.send_comp,← Functor.map_comp]
  exact unity h β q (f ≫ g) i p (t ..)

abbrev pebble := h.zone.image (mag (Cost ∘ soil) 0) pin

lemma wing (a : ↥s) (ha : ∀ i, i = a) :
    ∃ (f : vunit _ ⟶ pebble h) (g : pebble h ⟶ vunit _), ∀ i p,
      ∑ r, g.mat (⟨i,r⟩,p) () () * f.mat (⟨i,r⟩,p) () () = 1 := by
  obtain ⟨f,g,t⟩ := realize_burst h _ (look h (home_iso h)).some (fly h a ha)
    (look h (target_iso h)).some
  refine ⟨f,g,fun i p => (Finset.sum_congr rfl (fun r _ => ?_)).trans (t i p)⟩
  rw [Proj.Hom.mat_comp, MF.mul_apply,Matrix.mul_apply]
  exact (Fintype.sum_unique (fun _ : Unit => _)).symm

abbrev copies (i : Motion.Place) : ℕ := 2^levels i

abbrev Package (hs : C.Zone s) := Gear.Ampli ((C.region s).base Cost) hs.air.p

lemma unary (a : ↥s) (ha : ∀ i, i = a) :
    ∃ A : Package h.zone, A.n = copies := by
  obtain ⟨f,g,t⟩ := wing h a ha
  let e i : Fin (copies i) ≃ sprig (levels i) :=
    (Fintype.equivFinOfCardEq (card_sprig _)).symm
  let p : Cab 0 := ⟨.full, by simp⟩
  let r (i) (j : Fin (copies i)) : Leaf levels × Cab 0 := (⟨i,e i j⟩,p)
  refine ⟨{
    n := copies
    size := ?_
    f i j := f.mat (r i j) () ()
    g i j := g.mat (r i j) () ()
    wf := ?_
    wg := ?_
    sf _ _ := f.good.mem ..
    sg _ _ := g.good.mem ..
    left := ?_
    right := ?_
    total i := ((e i).sum_comp (fun j => g.mat (⟨i,j⟩,p) () () * f.mat (⟨i,j⟩,p) () ())).trans (t i p)
    }, rfl⟩
  · exact (Garden.count levels_lin).moderate.congr fun i => by rw [card_sprig]
  · obtain ⟨P,w⟩ := f.good.wt
    exact ⟨P,fun i => w ⟨r i.1 i.2,(),()⟩⟩
  · obtain ⟨P,w⟩ := g.good.wt
    exact ⟨P,fun i => w ⟨r i.1 i.2,(),()⟩⟩
  · intro i j
    have v := congrArg (fun m => m (r i j) () ()) f.left_eq
    rw [MF.mul_apply,Matrix.mul_apply] at v
    exact (Fintype.sum_unique (fun _ : Unit => _)).symm.trans v
  · intro i j
    have v := congrArg (fun m => m (r i j) () ()) g.right_eq
    rw [MF.mul_apply,Matrix.mul_apply] at v
    exact (Fintype.sum_unique (fun _ : Unit => _)).symm.trans v

lemma empty (h : C.Zone ∅) : ∃ A : Package h, A.n = fun _ => 1 :=
  ⟨{
    n _ := 1
    size := .const ..
    f _ _ := 1
    g _ _ := 1
    wf := ScaledWeight.id
    wg := ScaledWeight.id
    sf _ _ := one_mem _
    sg _ _ := one_mem _
    left _ _ := (mul_one _).trans (C.p_empty _)
    right _ _ := (one_mul _).trans (C.p_empty _)
    total _ := by simp
   },rfl⟩

variable {t z : Finset ℝ}

lemma combine (d : SplitZone s t z) (hz : C.Zone z)
    (A : Package (d.zoneL hz)) (B : Package (d.zoneR hz)) :
    ∃ P : Package hz, P.n = fun i => A.n i * B.n i := by
  let n (i) := A.n i * B.n i
  let l (i) (j : Fin (n i)) := (finProdFinEquiv.symm j).1
  let r (i) (j : Fin (n i)) := (finProdFinEquiv.symm j).2
  let l' (w : Σ i, Fin (n i)) : Σ i, Fin (A.n i) := ⟨w.1,l w.1 w.2⟩
  let r' (w : Σ i, Fin (n i)) : Σ i, Fin (B.n i) := ⟨w.1,r w.1 w.2⟩
  have split i : (d.zoneL hz).air.p i * (d.zoneR hz).air.p i = hz.air.p i := d.p_join hz _
  refine ⟨{
    n := n
    size := (A.size.mul B.size).congr fun _ => (Nat.cast_mul ..).symm
    f i j := B.f i (r i j) * A.f i (l i j)
    g i j := A.g i (l i j) * B.g i (r i j)
    wf := ((B.wf.reindex r').mul (A.wf.reindex l')).of_le (fun _ => (zero_add _).le)
    wg := ((A.wg.reindex l').mul (B.wg.reindex r')).of_le (fun _ => (zero_add _).le)
    sf _ _ := mul_mem (C.RS_mono d.sub_right (B.sf ..)) (C.RS_mono d.sub_left (A.sf ..))
    sg _ _ := mul_mem (C.RS_mono d.sub_left (A.sg ..)) (C.RS_mono d.sub_right (B.sg ..))
    left := ?_
    right := ?_
    total := ?_
    }, rfl⟩
  · intro i j
    have c := (d.zoneL hz).RS_comm (d.zoneR hz) d.disjoint
      ((d.zoneL hz).air.mem i) (B.sf i (r i j))
    rw [← split, mul_assoc, ← mul_assoc _ (B.f _ _), B.left, c.left_comm, A.left]
  · intro i j
    have c := (d.zoneL hz).RS_comm (d.zoneR hz) d.disjoint
      ((d.zoneL hz).air.mem i) (B.sg i (r i j))
    rw [← split, ← mul_assoc, c.symm.right_comm, A.right, mul_assoc, B.right]
  · intro i
    rw [← Equiv.sum_comp (finProdFinEquiv (m := A.n i)), Fintype.sum_prod_type]
    simp only [l,r, Equiv.symm_apply_apply]
    -- Final sum manipulation as in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Ampli.bridge`.
    simp_rw [mul_assoc, ← Finset.mul_sum,
      ← mul_assoc (B.g i _) (B.f i _), ← Finset.sum_mul, B.total, one_mul, A.total]

lemma assemble : ∃ P : Package h.zone, P.n = fun i => copies i ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using empty h.zone
  | @insert a s ha ih =>
    have d : SplitZone {a} s (insert a s) := by constructor <;> simp [ha]
    obtain ⟨A,e⟩ := unary (h.mono d.sub_left) ⟨a, by simp⟩ (by simp)
    obtain ⟨B,f⟩ := ih (h.mono d.sub_right)
    obtain ⟨P,l⟩ := combine d h.zone A B
    exact ⟨P, by rw [l,e,f,Finset.card_insert_of_notMem ha]; simp only [pow_succ']⟩

lemma remiges :
    ∃ P : Package h.zone, P.n = (fun i => copies i ^ s.card) ∧
      ∀ j, P.f .full j = 1 ∧ P.g .full j = 1 := by
  classical
  obtain ⟨A,e⟩ := assemble h
  have eq : h.zone.air.p .full = 1 := h.zone.p_full
  refine ⟨{
    n := A.n
    size := A.size
    f i j := if i = .full then 1 else A.f i j
    g i j := if i = .full then 1 else A.g i j
    wf := ScaledWeight.ite _ ScaledWeight.id A.wf
    wg := ScaledWeight.ite _ ScaledWeight.id A.wg
    sf i j := by split; exact one_mem _; exact A.sf i j
    sg i j := by split; exact one_mem _; exact A.sg i j
    left i j := by split; subst i; simp [eq]; exact A.left i j
    right i j := by split; subst i; simp [eq]; exact A.right i j
    total := ?_
    }, e, fun _ => ⟨ite_eq_left rfl,ite_eq_left rfl⟩⟩
  intro i
  by_cases w : i = .full
  · subst i
    simp [e,copies,levels,height]
  · simpa only [ite_eq_right w] using A.total i

theorem full_corner (hs : C.Zone s) :
    ∃ P : Package hs, P.n = (fun i => copies i ^ s.card) ∧
      ∀ j, P.f .full j = 1 ∧ P.g .full j = 1 := by
  have k : tasks C.R s 0 (Pixel.cast C.R s 0 0).kit := by
    rw [tasks_eq]; exact ⟨le_rfl,_,rfl⟩
  exact remiges (hs.covers k)

theorem conclusion (hs : C.Zone s) : Nonempty (Package hs) :=
  ⟨(full_corner hs).choose⟩

end Remiges
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
