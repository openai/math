module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Request
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Frame
import OAI.NumberTheory.BSD.RADCOM.HMat.IntegralFrame

/-!
# Grid construction for ray queries

Use rectangular parametrization of the fibre: (t,y) ↦ y+w(t-v y),
if v w = 1. A complementary matrix lets us pull a sheet back along
this parametrization, and complete the result to a sheet without
changing orders at any given arc.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open AG AG.Space C04.Raster QMat Curve

variable {E : Curve} {g R : ℕ} {δ : ℝ}

def Reaches (x : Fin g → Path E) : Query g (Site E) → Prop
  | .axis a => Visits x a.active a.label
  | .ray v p => shade (act (prj g v) x ()) = shade (rise p)

def Dark (s : (Box E (Fin g)).Fn) (q : Query g (Site E)) (r : ℝ) : Prop :=
  ∀ x, Reaches x q → High (rd x s) r

/-- Property of emitted masks at query q. -/
structure Samples (R : ℕ) (δ : ℝ) (q : Query g (Site E))
    (m : Finset (Mask g (Site E))) : Prop where
  closed (H : AddSubgroup (Site E)) (hd : E.dyadic ≤ H) (hq : q.All (· ∈ H)) :
    ∀ a ∈ m, a.All (· ∈ H)
  reaches (a) (ha : a ∈ m) (x) : Visits x a.active a.label → Reaches x q
  clears {N : ℕ} (hN : 0 < N) (he : Even N) {s} (hs : s ∈ (sheet E (fun _ => N * R)).sects)
    {r} (h : ∀ a ∈ m, Clears s a.active a.label r) : Dark s q (r - (N*δ + g))

private lemma axis (a : Mask g (Site E)) (hδ : 0 ≤ δ) :
    Samples R δ (.axis a) {a} where
  closed _ _ hq b hb := Finset.mem_singleton.mp hb ▸ (show a.All _ from hq)
  reaches b hb x := by rw [Finset.mem_singleton.mp hb]; exact id
  clears := by
    intro N hN he s hs r h x hx
    exact (h a (by simp) x hx).mono (sub_le_self _ (by positivity))

section Param
variable {ι : Type} [Fintype ι]

private def param (v : QRow ι) (w : QCol ι) : QMat ι (Option ι) :=
  select (@some ι) + w * (unitRow none - v * select (@some ι))

variable {G : Type} [AddCommGroup G] {v : QRow ι} {w : QCol ι}
  (hv : v.EntriesIn qInt) (hw : w.EntriesIn qInt)

include hv hw in
private lemma whole_param : (param v w).EntriesIn qInt :=
  (entriesIn_select qInt (@some ι)).add (hw.mul ((entriesIn_unitRow qInt (@none ι)).sub (hv.mul (entriesIn_select qInt (@some ι)))))

include hv hw in
private lemma ray_param (e : v * w = 1) (x : Option ι → G) :
    act v (act (param v w) x) () = x none := by
  rw [←act_mul hv (whole_param hv hw), param, QMat.mul_add, ←QMat.mul_assoc, e,
    QMat.one_mul, add_sub_cancel, act_unit]

private def cons (a : G) (y : ι → G) : Option ι → G
  | none => a
  | some i => y i

include hv hw in
private lemma lift_param (y : ι → G) :
    act (param v w) (cons (act v y ()) y) = y := by
  have hs := entriesIn_select qInt (@some ι)
  have hu := entriesIn_unitRow qInt (@none ι)
  have e : act (select some) (cons (act v y ()) y) = y :=
    funext fun i => act_select some _ i
  have e' : act (unitRow none) (cons (act v y ()) y) = act v y :=
    funext fun | () => act_unit none _
  rw [param, act_add hs (hw.mul (hu.sub (hv.mul hs))),
    act_mul hw (hu.sub (hv.mul hs)), act_sub hu (hv.mul hs),
    act_mul hv hs, e, e', sub_self, map_zero, add_zero]

end Param

lemma visits_act {ι κ : Type} [Fintype ι] [Fintype κ] (A : QMat ι κ)
    {p : κ → Site E} {x : κ → Path E} (hx : Visits x Finset.univ p) :
    Visits (act A x) Finset.univ (act A p) := by
  intro i _
  rw [map_act, map_act _ rise, map_act]
  rw [show (fun j => shade (x j)) = (fun j => shade (rise (p j))) from
    funext (fun j => hx j (Finset.mem_univ j))]

variable [CubeLaw] [Unary] [JetDivision]

/-- Complete a pullback to a sheet, targeting any path. -/
private lemma pad {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {n c : ℕ}
    (hn : 1 < n) (he : Even n)
    {A : QMat ι κ} {B : QMat μ κ} (ha : A.EntriesIn qInt) (hb : B.EntriesIn qInt)
    (hc : A.sq + B.sq = c • (1 : HMat κ))
    {s} (hs : s ∈ (sheet E (fun _ : ι => n)).sects)
    (x : κ → Path E) :
    ∃ t ∈ (sheet E (fun _ : κ => n*c)).sects,
      Associated (rd (act A x) s) (rd x t) ∧
      ∀ p r, Clears s Finset.univ (act A p) r → Clears t Finset.univ p r := by
  let L := sheet E (fun _ : ι => n)
  let M := sheet E (fun _ : μ => n)
  let Z := L.pull (beam E A) + M.pull (beam E B)
  let D := sheet E (fun _ : κ => n*c)
  have hz : Tracks Z ((n*c) • 1) := by
    rw [SemigroupAction.mul_smul, ← hc, smul_add]
    exact (tracks_flat_pull E he ha).add (tracks_flat_pull E he hb)
  have hr : (D-Z).Ready 0 := hz.ready (tracks_flat E (he.mul_right c))
  obtain ⟨u, hu, hu'⟩ := sheet_unit (fun _ => hn) (act B x)
  have hm : ((beam E A).comap s * (beam E B).comap u) ∈ Z.sects :=
    Line.mul_mem (Line.comap_mem _ _ hs) (Line.comap_mem _ _ hu)
  refine ⟨_, hr.canon_mul_mem_iff.mpr hm, ?_, ?_⟩
  · rw [map_mul, map_mul, rd_comap, rd_comap, mul_comm, _root_.mul_assoc]
    have hv := hu'.mul (((D-Z).canon_isUnit 0).map (rd x))
    exact ⟨hv.unit,rfl⟩
  · intro p r h y hy
    rw [map_mul, map_mul, rd_comap]
    exact ((h _ (visits_act A hy)).mul_right _).mul_left _

omit [CubeLaw] [Unary] [JetDivision] in
private lemma gridSize (E : Curve) (g c R : ℕ) (hδ : 0 < δ) :
    ∃ G : Finset (Site E), 0 < G.card ∧ (∀ p ∈ G, p ∈ E.dyadic) ∧
      ∀ N : ℕ, g * (((N*R*c : ℕ) : ℝ) / G.card) ≤ N * δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((g:ℝ)*R*c / δ)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hinf : (E.dyadic : Set (Site E)).Infinite :=
    Set.infinite_coe_iff.mp (inferInstanceAs (Infinite E.dyadic))
  obtain ⟨G,hG,rfl⟩ := hinf.exists_subset_card_eq n
  refine ⟨G, by exact_mod_cast hn', fun _ h => hG h, fun N => ?_⟩
  push_cast
  rw [←mul_div_assoc, div_le_iff₀ hn']
  calc
    _ = N * ((g:ℝ)*R*c) := by ring
    _ ≤ N * (G.card * δ) := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hδ).mp hn).le (Nat.cast_nonneg _)
    _ = _ := by ring

variable [BandBasis] [BandAPI] [WidthRank] [JetRowThm]

private lemma ray (hR : 0 < R) (hδ : 0 < δ) (v : QRow ℕ) (hv : Ray g v) (p : Site E) :
    ∃ m, Samples R δ (.ray v p : Query g _) m := by
  classical
  let V := prj g v
  let hV := hv.normed_prj.int
  obtain ⟨w,hw,ev⟩ := hv.normed_prj.exists_section
  let A := param V w
  have ha : A.EntriesIn qInt := whole_param hV hw
  obtain ⟨c,m,B,hb,hc,e⟩ := ha.exists_complement
  obtain ⟨G,hG,hd,hc'⟩ := gridSize E g c R hδ
  let I := Option (Fin g)
  let gp (i : I) := if i = none then {p} else G
  let mask (q) : Mask g (Site E) := ⟨Finset.univ, act A q⟩
  refine ⟨(Fintype.piFinset gp).image mask, ?_, ?_, ?_⟩
  · intro H hdH hp a ha'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha'
    apply mem_act
    intro i
    have hi := Fintype.mem_piFinset.mp hq i
    dsimp [gp] at hi
    split at hi
    · rw [Finset.mem_singleton.mp hi]
      exact hp
    · exact hdH (hd _ hi)
  · intro a ha' x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha'
    change Visits x Finset.univ (act A q) at hx
    have hm := visits_act V hx () (Finset.mem_univ _)
    have he : act V (act A q) () = p :=
      (ray_param hV hw ev q).trans (by simpa [gp] using Fintype.mem_piFinset.mp hq none)
    rwa [he] at hm
  · intro N hN he s hs r ht y hy
    let x := cons (act V y ()) y
    have hn : 1 < N*R := by
      apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ hR)
      obtain ⟨_,rfl⟩ := he
      omega
    obtain ⟨t,mt,assoc,hclear⟩ := pad hn (he.mul_right R) ha hb e hs x
    obtain ⟨u,rfl⟩ := make_surj (fun _ => by positivity) mt
    rw [show act A x = y from lift_param hV hw y] at assoc
    have hx : Visits x {none} (fun _ => p) := by intro i hi; rw [Finset.mem_singleton.mp hi]; exact hy
    refine High.assoc (High.mono (clears_grid (r := r) (v := u) hG ?_ x hx) ?_) assoc.symm
    · intro q hq hg
      refine hclear q r (ht (mask q) (Finset.mem_image_of_mem mask
        (Fintype.mem_piFinset.mpr fun i => ?_)))
      dsimp [gp]
      split
      · rename_i hi
        exact Finset.mem_singleton.mpr (hq i (Finset.mem_singleton.mpr hi))
      · exact hg i (by simpa)
    · rw [Finset.sum_const, Finset.card_compl, Finset.card_singleton,
        Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      linarith [hc' N]

structure Mist (sp : Spray E g) (R : ℕ) (δ : ℝ) : Prop where
  pos : 0 < R
  small : 0 < δ
  samples (q : Query g (Site E)) (hq : q.Valid) : Samples R δ q (sp.emit q)

lemma mist_exists (E : Curve) (g : ℕ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ sp : Spray E g, Mist sp R δ := by
  classical
  let m (v : QRow ℕ) (p : Site E) :=
    if h : Ray g v then (ray hR hδ v h p).choose else ∅
  refine ⟨⟨m⟩, hR, hδ, ?_⟩
  rintro (a|⟨v,p⟩) h
  · exact axis _ hδ.le
  · change Samples R δ _ (m v p)
    change Ray g v at h
    dsimp [m]
    rw [dite_eq_left h]
    exact (ray hR hδ v h p).choose_spec


namespace Mist

variable {sp : Spray E g} {N copies : ℕ} {q : Query g (Site E)} {t : ℝ}

omit [CubeLaw] [Unary] [JetDivision] [BandBasis] [BandAPI] [WidthRank] [JetRowThm] in
lemma closed (h : Mist sp R δ) : sp.Closed := by
  intro H hd q hq
  refine (h.samples q hq).closed H ?_
  rintro _ ⟨k,hk⟩
  exact hd k hk

local notation "S" => sourceSlot g R N copies

variable {v : (sourceSlot g R N copies).idx → KB}

omit [CubeLaw] [Unary] [JetDivision] [BandBasis] [BandAPI] [WidthRank] [JetRowThm] in
lemma killed_iff :
    Killed v (sp.rows E.adapt S q t) ↔ ∀ a ∈ sp.emit q, Killed v (a.rows E.adapt S t) := by
  simp only [Spray.rows, killed_iSup]

omit [BandAPI] [WidthRank] in
lemma killed (h : Mist sp R δ) (hN : 0 < N) (hq : q.Valid)
    (hv : ∀ b, Dark (part E S v b) q (N*t + drag g 0)) :
    Killed v (sp.rows E.adapt S q t) :=
  killed_iff.mpr fun a ha => (source_age hN).killed
    (fun b x hx => hv b x ((h.samples q hq).reaches a ha x hx))

omit [CubeLaw] [Unary] in
lemma dark (h : Mist sp R δ) (hN : 0 < N) (he : Even N) (hq : q.Valid)
    (hv : Killed v (sp.rows E.adapt S q t)) (b) :
    Dark (part E S v b) q (N*t - drag g 0 - (N*δ + g)) :=
  (h.samples q hq).clears hN he (make_mem (fun _ => Nat.mul_pos hN h.pos) _)
    (fun a ha => (source_age hN).clears (killed_iff.mp hv a ha) b)

lemma pair {L : ℕ} (h : Mist sp R δ) (hN : 0 < N) (he : Even N)
    (hs : 2 * drag g 0 + (N*δ + g) ≤ N * slack L) :
    sp.Pair E.adapt S L := by
  have aux {q q' : Query g (Site E)} (hq : q.Valid) (hq' : q'.Valid) (t : ℝ)
      (himp : ∀ x, Reaches x q → Reaches x q') :
      sp.rows E.adapt S q t ≤ sp.rows E.adapt S q' (t + slack L) :=
    killed_le fun _ hv => h.killed hN hq
      (fun b x hx => (h.dark hN he hq' hv b x (himp x hx)).mono (by linarith))
  constructor
  · intro i j hij p p' t
    refine aux (by trivial) (by exact ray_add hij.ne) _ (fun x hx => ?_)
    rw [Reaches, prj_add, prj_unitRow, prj_unitRow,
      act_add (entriesIn_unitRow _ _) (entriesIn_unitRow _ _), Pi.add_apply,
      act_unit, act_unit, map_add, hx i (by simp), hx j (by simp),
      Mask.label_pair_left, Mask.label_pair_right hij.ne, map_add, map_add]
  · intro i j hij p p' t
    refine aux (by trivial) (by exact ray_sub hij) _ (fun x hx => ?_)
    rw [Reaches, prj_sub, prj_unitRow, prj_unitRow,
      act_sub (entriesIn_unitRow _ _) (entriesIn_unitRow _ _), Pi.sub_apply,
      act_unit, act_unit, map_sub, hx i (by simp), hx j (by simp),
      Mask.label_pair_left, Mask.label_pair_right hij.ne, map_sub, map_sub]

end Mist
end OAI.NumberTheory.BSD.RADCOM.Sand
