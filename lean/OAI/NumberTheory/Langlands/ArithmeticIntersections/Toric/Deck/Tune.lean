module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Pick
import OAI.NumberTheory.Langlands.CompletelySplitBasic
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam
import OAI.NumberTheory.Langlands.FinPlace.FrobRestrict
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Yard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Fuel
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score

/-!
# Specialization routes

Frobenius pitch and contact across colors; equality of
sendings derived using exact strict-level crossings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open ArithmeticGeometry.Langlands
open Axis First _root_.NumberField
open scoped Ac

open Pave Mixed

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

abbrev Clear (r : Port τ F) := r.place.ramIdx ℚ = 1



namespace Bundle

open Langlands

variable [Powered M] [ScoutTheory] {s : Finset F.G}

lemma sp_indep (r : Glass τ F) (hr : Clear r.toPort) (H : Bundle W s I h) :
    s.SupIndep (fun c => r.sp (rect M W a c I h)) := by
  classical
  intro t ht d hd n
  have le : t.sup (fun c => r.sp (rect M W a c I h)) ≤
      r.sp (t.sup (rect M W a · I h)) :=
    Finset.sup_le (fun _ mem => r.mono (Finset.le_sup (f := (rect M W a · I h)) mem))
  apply Disjoint.mono_right le
  rw [rect_group, disjoint_iff]
  refine ScoutTheory.colorSplit (power M) r.inc r.v (axes a) W I.lo I.hi
    {d} t h r.l r.u hr (Port.narrow ..) (by simpa) ?_ r.le
  have b := H.subset (show insert d t ⊆ s from Finset.insert_subset hd ht)
  unfold Bundle at b
  simpa [braid] using b

lemma sp_sup (r : Glass τ F) (hr : Clear r.toPort) (H : Bundle W s I h)
    {x : F.G → Cut M W a F} (hx : ∀ c ∈ s, x c ≤ rect M W a c I h) :
    r.sp (s.sup x) = s.sup (fun c => r.sp (x c)) := by
  have gen := H.indep.mono hx
  have loc := (H.sp_indep r hr).mono fun _ m => r.mono (hx _ m)
  refine Eq.symm (eq_of_le_of_rk_ge (Finset.sup_le fun _ m => r.mono (Finset.le_sup m)) ?_)
  rw [r.rk_sp, gen.rk_sup rk_bot, loc.rk_sup rk_bot, Finset.mul_sum]
  simp [r.rk_sp]

end Bundle

def Port.frob (r : Port τ F) := r.place.arFrob ℚ

lemma twist_one {p : Apple} (hp : p.Over F) : twist (1 : F.G) p = p := by
  simpa [Apple.galois_one] using twist_apply hp 1

lemma actual_mul (hp : Over F P) (c d : F.G) :
    actual (c*d) P = actual c (actual d P) :=
  funext fun i => twist_mul (hp i) ..

variable [Powered M] [ScoutTheory] {k : Vec g}

lemma pitch (r : Glass τ F) (hr : Clear r.toPort)
    (ha : Pos a) (hp : Over F P) (hk : 0 ≤ k)
    {j : ℤ} {J : Band} (sh : J = I.shift (j * r.log))
    {Q} (same : actual (r.frob ^ j) Q = P) (hq : Over F Q)
    {t : ℝ} (e : Fits W F J t) (step : h ≤ t)
    (tm : r.dur ≤ (t-h)*Real.exp (min I.lo J.lo)*r.log) :
    r.sp (pit M W a c I P k h) ≤
      r.sp (pit M W a (c*r.frob ^ j) J Q k t) := by
  subst J
  have f : Fits W F I h := (show Fits W F I t from by simpa [Fits] using e).mono step
  apply le_trans (low_sp r ha hp f (drop_cone hk)).le
  refine iSup_le fun y => iSup_le fun dy => iSup_le fun u => iSup_le fun ⟨hu,l⟩ => ?_
  let v := u+(t-h)
  change u < h - k ⬝ᵥ y at l
  have le : u ≤ v := by unfold v; linarith
  apply le_trans _ (r.mono (tile_le_pit dy (hu.trans_le le) (by unfold v; linarith)))
  obtain ⟨V,ht⟩ := ((safe_R (actual_over hp c) dy).tall W).exists
  have pl := split_R (actual_over hp c) dy
  have uh : u ≤ h := by linarith [dy.dot hk]
  have vt : v ≤ t := by unfold v; linarith
  rw [tile_eq dy.pos, tile_eq dy.pos, actual_mul hq, same,
    sp_span r (f.mono uh).loaded ht (pl.plenty r), sp_span r (e.mono vt).loaded ht (pl.plenty r)]
  apply Mor.push_mono
  apply ScoutTheory.pitch (power M) r.inc r.v (axes y) V I.lo I.hi c j u v r.l r.u
    hr (Port.narrow ..) hu.le le r.le
  rw [show v-u = t-h by unfold v; ring]
  exact tm

omit [ScoutTheory] in
lemma pit_cap (hk : 0 ≤ k) :
    pit M W a c I P k h ≤ rect M W a c I h :=
  low_rect (drop_cone hk)

section
omit [ScoutTheory]
open _root_.Filter _root_.Topology

lemma send_gt {L X : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
    (R : Prism L o) {f q : Score L} (hf : f.Bounded) (hq : q.Bounded)
    (hn : 0 ≤ q)
    (cross : ∀ s t, 0 ≤ s → s < t → R.strip s t (f.gt t) ≤ R.strip s t (q.gt s)) :
    R.send f ≤ R.send q := by
  refine ((R.sends_bounded hf).le_iff_cross (R.sends_bounded hq)).mpr fun s t st => ?_
  rcases lt_or_ge s 0 with hs|hs
  · rw [gt_neg hn hs]
    exact R.strip_mono _ _ le_top
  rw [← inf_eq_left]
  refine eq_of_le_of_rk_ge inf_le_left ?_
  rw [R.rk_strip st.le]
  refine le_of_tendsto ((continuous_const.add ((continuous_id'.sub continuous_const).mul
    continuous_const)).tendsto t |>.mono_left (nhdsWithin_le_nhds (s := Set.Iio t))) ?_
  filter_upwards [Ioo_mem_nhdsLT st] with u ⟨su,ut⟩
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  rw [← R.rk_strip su.le]
  exact rk_mono (le_inf (R.strip_mono_right _ ut.le _)
    (((R.strip_mono _ _ (f.ge_le_gt ut)).trans (cross s u hs su)).trans
      (R.strip_mono_right _ ut.le _)))

end


omit [ScoutTheory] in
inductive Signal (r : Port τ F) (k : Vec g) (β : ℝ) (d : F.G)
    (I J : Band) (P Q : Mark g) : Prop where
| pitch (j : ℤ) (f : d = r.frob ^ j) (sh : J = I.shift (j * r.log))
    (same : actual d Q = P) (rate : β ≤ Real.exp (min I.lo J.lo) * r.log)
| slip (i : Fin g) (f : d = 1) (sh : J = I) (same : ∀ s, s ≠ i → P s = Q s)
    (pos : 0 < k i) (charge : k i * r.log ≤ Apple.contact r.place (P i) (Q i))
    (rate : k i * β ≤ Real.exp I.lo * Apple.contact r.place (P i) (Q i))

namespace Signal

variable {d : F.G} {β : ℝ} {J : Band} {Q : Mark g}

section
omit [ScoutTheory]
variable {r : Port τ F}

lemma contact_swap (z : FinPlace F) (x y : Apple) :
    Apple.contact z x y = Apple.contact z y x := by
  unfold Apple.contact Apple.dist
  rw [show x.det' F y = -(y.det' F x) by unfold Apple.det'; ring]
  simp

lemma symm (S : Signal r k β d I J P Q) (hq : Over F Q) :
    Signal r k β d⁻¹ J I Q P := by
  cases S with
  | pitch j f sh same rate =>
    subst d J P
    refine .pitch (-j) (by simp) ?_ ?_ (by rwa [min_comm])
    · rw [← FBand.shift_add]; simp
    · rw [← actual_mul hq, inv_mul_cancel]
      exact funext fun i => twist_one (hq i)
  | slip i f sh same pos charge rate =>
    subst d J
    refine .slip i (by simp) rfl (fun _ n => (same _ n).symm) pos ?_ ?_ <;> rwa [contact_swap]

lemma len (S : Signal r k β d I J P Q) : J.len = I.len := by
  cases S <;> (subst J; simp)

end

lemma cross [BoxBranchAPI] {r : Glass τ F} (S : Signal r.toPort k β d I J P Q)
    (hr : Clear r.toPort)
    (ha : Pos a) (hp : Over F P) (hq : Over F Q) (hk : 0 ≤ k)
    {t : ℝ} (e : Fits W F J t) (step : h ≤ t) (tm : r.dur ≤ (t-h)*β) :
    r.sp (pit M W a c I P k h) ≤
      r.sp (pit M W a (c*d) J Q k t) := by
  cases S with
  | pitch j f sh same rate =>
    subst d
    apply Deck.pitch r hr ha hp hk sh same hq e step
    rw [mul_assoc]
    exact tm.trans (mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr step))
  | slip i f sh same pos charge rate =>
    subst d J
    rw [mul_one]
    apply Deck.slip r ha hp hq same hk pos step charge _ e
    refine (mul_le_mul_of_nonneg_left tm pos.le).trans ?_
    rw [mul_left_comm, mul_assoc (t-h)]
    exact mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr step)


variable [BoxBranchAPI] {r : Port τ F} {E : GField} {e : E ≤ F} {b b' : E.G}
    {p q : Fin g → Point F} {v : Vec g}

lemma cr (S : Signal r (slope h a v) β d I J (markOf p) (markOf q))
    (hr : Clear r) (ha : Pos a) (hw : 0 < W.w) (hv : 0 ≤ v) (hb : 0 < β) (hh : 0 < h)
    (fi : Fits W E I h) (col : b' = b * GField.res e d) {s t} (hs : 0 ≤ s) (st : s < t) :
    (r.look st.le).sp ((((yard M W a e b).simplex (blk I h) p v).scale (h*β)).gt t) ≤
    (r.look st.le).sp ((((yard M W a e b').simplex (blk J h) q v).scale (h*β)).gt s) := by
  have fj : Fits W E J h := by simpa [Fits,S.len] using fi
  have pos := mul_pos hh hb
  have hk := slope_nonneg hh ha hv
  have ht := hs.trans st.le
  rw [Score.gt_scale _ pos, Score.gt_scale _ pos,
    yard_gt ha hw hh fi _ hv (div_nonneg ht pos.le), yard_gt ha hw hh fj _ hv (div_nonneg hs pos.le)]
  let z := r.look st.le
  have step : h*(1-t/(h*β)) ≤ h*(1-s/(h*β)) := by gcongr
  have le : h*(1-s/(h*β)) ≤ h := mul_le_of_le_one_right hh.le (sub_le_self _ (by positivity))
  apply le_trans ((Bundle_fiber.mpr fi).sp_sup z hr
    (x := fun c => pit M W a c I (markOf p) (slope h a v) (h*(1-t/(h*β)))) (fun _ _ =>
    (pit_cap hk).trans (rect_mono le_rfl (step.trans le)))).le
  refine Finset.sup_le (fun c m => ?_)
  have mem : c*d ∈ fiber e b' := by simp [col, mem_fiber.mp m]
  apply le_trans _ (z.mono (Finset.le_sup (f := fun c => pit M W a c J (markOf q) (slope h a v) (h*(1-s/(h*β)))) mem))
  apply cross (r := z) S hr ha (markOver p) (markOver q) hk ((fj.ascend e).mono le) step
  change t-s ≤ _
  exact le_of_eq (by field_simp; ring)

lemma sends (S : Signal r (slope h a v) β d I J (markOf p) (markOf q))
    (hr : Clear r) (ha : Pos a) (hw : 0 < W.w) (hv : 0 ≤ v) (hb : 0 < β) (hh : 0 < h)
    (fi : Fits W E I h) (col : b' = b * GField.res e d)
    (L : (M.ar r.n).Room (M.shift r.n) r.v (Page W a F)) :
    L.prism.send (((yard M W a e b).simplex (blk I h) p v).scale (h*β)) ≤
    L.prism.send (((yard M W a e b').simplex (blk J h) q v).scale (h*β)) := by
  have pos := mul_pos hh hb
  apply send_gt _ (Score.Bounded.scale (Pavement.simplex_inRange ..).bounded _)
    (Score.Bounded.scale (Pavement.simplex_inRange ..).bounded _)
  · have ran := ((yard M W a e b').simplex_inRange (blk J h) q v).scale pos.le
    rw [mul_zero] at ran
    exact ran.1
  intro s t hs st
  rw [L.prism_strip, L.prism_strip, L.lift_le]
  exact S.cr hr ha hw hv hb hh fi col hs st

lemma matches' (S : Signal r (slope h a v) β d I J (markOf p) (markOf q))
    (hr : Clear r) (ha : Pos a) (hw : 0 < W.w) (hv : 0 ≤ v) (hb : 0 < β) (hh : 0 < h)
    (fi : Fits W E I h) (col : b' = b * GField.res e d) :
    M.Match r.n r.v (h*β) 0
      ((yard M W a e b).simplex (blk I h) p v)
      ((yard M W a e b').simplex (blk J h) q v) :=
  Machine.Match.exact fun L => le_antisymm
    (S.sends hr ha hw hv hb hh fi col L)
    ((S.symm (markOver q)).sends hr ha hw hv hb hh
      (by simpa [Fits,S.len] using fi) (by simp [col]) L)

end Signal

variable {n : ℕ}

def clearAt (f : F ≤ τ.K n) (v : FinPlace (τ.K n)) :=
  Clear (τ := τ) ⟨n,f,v⟩

section
omit [ScoutTheory]
open _root_.Filter

lemma eventually_clear (f : F ≤ τ.K n) : ∀ᶠ v in cofinite, clearAt f v :=
  (FinPlace.tendsto_restrict (GField.incl f)).eventually (FinPlace.eventually_ramIdx ℚ F)

lemma frob_eq (r : Port τ F) (hr : Clear r) :
    r.frob = GField.res r.inc (r.v.arFrob ℚ) :=
  (FinPlace.eq_arFrob_restrict (GField.incl r.inc) (Subsingleton.elim ..) rfl hr
    (fun _ => (GField.incl_res ..).symm)).symm

lemma contact_ge (r : Port τ F) (hr : Clear r) {x y : Apple}
    (pos : 0 < Apple.contact r.place x y) :
    r.log ≤ Apple.contact r.place x y := by
  obtain ⟨k,hk,eq⟩ := Apple.contact_discrete hr pos
  rw [eq, Port.place, FinPlace.p_restrict]
  exact le_mul_of_one_le_left (Digit.logP_pos _).le (by exact_mod_cast hk)

end

variable [BoxBranchAPI] {E : GField} {e : E ≤ F} {b : E.G}

lemma slip_trades {f : F ≤ τ.K n}
    (ha : Pos a) (hw : 0 < W.w) {B : Block} (gB : B.Good (W.w * E.d))
    {p q : Fin g → Point F} {v : Vec g} {i : Fin g}
    (same : ∀ j, j ≠ i → p j = q j)
    (hv : 0 ≤ v) (hi : 0 < v i) (small : B.h * v i ≤ a i)
    {R cost} (sh : Shower (clearAt f) (p i) (q i) R)
    (bd : cost ≤ Real.exp B.x * a i / v i * R) :
    M.Trades ((yard M W a e b).simplex B p v) ((yard M W a e b).simplex B q v) cost := by
  obtain ⟨I,h,rfl⟩ := to_blk gB.1 gB.short
  obtain ⟨hh,fi⟩ := blk_good.mp gB
  have ai := ha i
  obtain ⟨s,ok,tot⟩ := sh
  let γ := Real.exp I.lo * a i / v i
  have gp : 0 < γ := by unfold γ; positivity
  let ctc (z : FinPlace (τ.K n)) := Apple.contact z (p i) (q i)
  let β z := γ / h * ctc z
  have pos (z : s) : 0 < β z := mul_pos (div_pos gp hh) (ok _ z.property).2
  refine ⟨n,s, fun z => h * β z, fun z => mul_pos hh (pos z), ?_, ?_⟩
  · refine bd.trans ((mul_le_mul_of_nonneg_left tot gp.le).trans_eq ?_)
    rw [Finset.mul_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl (fun z _ => by unfold β ctc; field_simp)
  · intro z
    let r : Port τ F := ⟨n,f,z⟩
    have hr : Clear r := (ok _ z.property).1
    refine Signal.matches' (d := 1) ?_ hr ha hw hv (pos z) hh fi (by simp)
    have eq : Apple.contact r.place (markOf p i) (markOf q i) = ctc z :=
      Apple.Over.contact_incl (p i).2 (q i).2 f z
    refine .slip i rfl rfl (fun s h => congrArg Subtype.val (same _ h))
      (div_pos (mul_pos hh hi) ai) ?_ ?_
    · exact (mul_le_of_le_one_left (Digit.logP_pos _).le ((div_le_one ai).mpr small)).trans
        (contact_ge r hr (eq.symm ▸ (ok _ z.property).2))
    · rw [eq]
      unfold slope β γ
      exact le_of_eq (by field_simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
