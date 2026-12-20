module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
public import OAI.NumberTheory.BSD.C11.F.Opt.SheetPrice
public import OAI.NumberTheory.BSD.C11.F.Opt.Interface
public import OAI.NumberTheory.BSD.C11.F.Opt.CutPrice
import OAI.NumberTheory.BSD.C11.B.DyeClosed
import OAI.NumberTheory.BSD.C05.Energy.Grad.Product
import OAI.NumberTheory.BSD.Prob.Energy.Neutral
import OAI.NumberTheory.BSD.C11.C.Lift.RepPi
import OAI.NumberTheory.BSD.C09.Chart.PiWindow
import OAI.NumberTheory.BSD.C05.Energy.Optimize

/-!
# EI payment for splitting

Uses grade stability and optimization, to feed the mass test criterion.
-/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR

variable {P : Paint} {L : Type 1} [RankLat L] {D : MatrixDegree P L}
    {X Y : P.Swatch}

lemma Basic.paysCut (h : D.Basic 0) (hc : D.Closed) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (D.view X).PaysCut (D.view Y) := by
  intro s hs k hk
  let U : Unit → L := fun _ => k
  let a : Unit → ℝ := fun _ => s
  have ha : 0 ≤ a := fun _ => hs
  have hU : ∀ i, D.reg (U i) := fun _ => hk
  have p := h.paid hc (D.on_bid hU hx ha).simple.regular (Request.on_bare hy)
  have e : (D.view X).bonus s k = D.channel (bid X U a) := by
    refine Degree.ext _ _ (fun _ => Iff.rfl) (fun x hx' => ?_)
    rw [D.d_channel_bid hx _ ha hx', Degree.d_bonus, D.d_view hx,
      max_eq_left hs, Fintype.sum_unique]
    exact hx'
  rw [Degree.cutPrice, sub_nonneg, e]
  change _ ≤ (D.view Y).spread (D.opt _)
  rw [D.spread_view p.1.regular.int hy, ← eval_bare, D.d_view hy]
  refine le_trans ?_ p.2
  rw [← bid_zero Y U, pay_bid]
  simp [U, a]

lemma EI.paysGraded [GradeTheory] (h : D.EI 0) (hc : D.Closed)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : P.PD (X+Y)) :
    (D.view X).PaysGraded (D.view Y) := by
  intro g hg _ hfx hfy
  change D.GradingRegular g at hg
  have u : (D.graded hg).Usable := by
    refine ⟨_, hp, ?_⟩
    have e := ((D.graded hg).ok_bare hx).mpr (by rw [D.view_graded hx hg]; exact hfx)
    have e' := ((D.graded hg).ok_bare hy).mpr (by rw [D.view_graded hy hg]; exact hfy)
    rw [← ok_bare _ hp.nonneg, bare_add]
    exact e.add e'
  have c : (D.graded hg).Closed := by
    refine closed_iff_view_pd.mpr fun Z hz => ?_
    rw [D.view_graded hz.nonneg]
    exact (hc.view hz).graded _
  rw [← D.view_graded hx hg, ← D.view_graded hy hg]
  exact (h.graded u).toBasic.paysCut c hx hy

end OAI.NumberTheory.BSD.Paints.MatrixDegree

namespace OAI.NumberTheory.BSD.QDegree
open HeckeWeil.AR QHerm Paints

variable [GradeTheory] {ι : Type} [Fintype ι] {β : Set.Ioc (0 : ℝ) 1}
    {L : Type 1} [RankLat L] {D : QDegree ι L} {X Y : QHerm ι}

lemma Level.paysGraded (h : D.Level β) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : (X+Y).PD) :
    (D.scalar X hx).PaysGraded (D.scalar Y hy) := by
  rw [← D.view_real_rinse β hx, ← D.view_real_rinse β hy]
  apply h.ei.paysGraded (h.closed.real _) (rinse_nonneg _ hx) (rinse_nonneg _ hy)
  rw [← map_add]
  exact rinse_pd β hp

end OAI.NumberTheory.BSD.QDegree

/-! ## Level subintervals -/

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR

variable {P : Paint} {L : Type*} [RankLat L] {D : MatrixDegree P L}

variable {J : Type} [Fintype J] {X Y : P.Swatch} {a : J → ℝ}

private theorem energy_bid0 (hx : 0 ≤ X) (hn : (D.view X).Neutral) (ha : 0 ≤ a) :
    D.energy (bid X (fun _ => ⊥) a) = 0 := by
  have e : D.channel (bid X (fun _ => ⊥) a) = D.view X := by
    refine Degree.ext _ _ (fun _ => Iff.rfl) (fun x h => ?_)
    rw [D.d_channel_bid hx _ ha h, D.d_view hx]
    simp
  rw [energy, e, hn.energy]

section Factor
variable {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, RankLat (N i)]
    {T : ∀ i, MatrixDegree P (N i)} {k : ι}

private lemma inflate {U : J → N k} (hu : ∀ j, (T k).reg (U j))
    (h : (pi T).Finite)
    (hn : ∀ i, i ≠ k → ∀ Z, 0 ≤ Z → ((T i).view Z).Neutral) :
    ∃ V : J → LatPi N, (∀ j, (pi T).reg (V j)) ∧
      (∀ X, 0 ≤ X → ∀ a, 0 ≤ a → (pi T).energy (bid X V a) = (T k).energy (bid X U a)) ∧
      (∀ X Y a b, (pi T).pay 0 (bid X V a) (bid Y V b) =
        (T k).pay 0 (bid X U a) (bid Y U b)) := by
  classical
  let V : J → LatPi N := fun j => ShaFiniteness.WProd.mk (Function.update (fun i => (⊥ : N i)) k (U j))
  have vk : (fun j => V j k) = U := funext fun _ => Function.update_self ..
  have vn {i} (hi : i ≠ k) : (fun j => V j i) = fun _ => ⊥ :=
    funext fun _ => Function.update_of_ne hi ..
  have hv (j) : (pi T).reg (V j) := by
    intro i
    by_cases hi : i = k
    · subst i
      rw [congrFun vk j]; exact hu _
    · rw [congrFun (vn hi) j]; exact (T i).reg_bot
  refine ⟨V,hv,?_,?_⟩
  · intro X hx a ha
    rw [energy_pi T (h.ok (bid_nonneg V hx ha)), Fintype.sum_eq_single k]
    · rw [Request.coord_bid, vk]
    · intro i hi
      rw [Request.coord_bid, vn hi]
      exact energy_bid0 hx (hn i hi X hx) ha
  · intro X Y a b
    have eq := pay_pi T (fun _ => 0) (regular_bid_pi hv X a) (regular_bid_pi hv Y b)
    rw [Finset.sum_const_zero] at eq
    rw [eq, Fintype.sum_eq_single k]
    · rw [Request.coord_bid, Request.coord_bid, vk]
    · intro i hi
      rw [Request.coord_bid, Request.coord_bid, vn hi, pay_bid]
      simp

lemma EI.factor_neutral (h : (pi T).EI 0)
    (hn : ∀ i, i ≠ k → ∀ Z, 0 ≤ Z → ((T i).view Z).Neutral) :
    (T k).EI 0 where
  finite := (finite_pi T).mp h.finite k
  symm := h.symm
  dec := by
    intro J _ U hu X Y hx hy a b ha hb
    obtain ⟨V,hv,he,hp⟩ := inflate hu h.finite hn
    have eq := h.dec hv hx hy ha hb
    rwa [he X hx a ha, hp, ← bid_add, he _ (add_nonneg hx hy) _ (add_nonneg ha hb), bid_add] at eq
  mix := by
    intro J _ U hu i x y a b c ha hb hc
    obtain ⟨V,hv,he,hp⟩ := inflate hu h.finite hn
    have eq := h.mix hv i x y ha hb hc
    have hx := P.probe_nonneg i x
    have hy := P.probe_nonneg i y
    rwa [he _ hx a ha, hp, tax, hp, ← bid_add,
      he _ (add_nonneg hx hy) _ (add_nonneg ha hb), bid_add] at eq

end Factor

section Interval
variable [GradeTheory] {N : Type 1} [RankLat N] {E : MatrixDegree P N}

private lemma cell_ei (h : E.EI 0) (hn : ∀ Z, 0 ≤ Z → (E.view Z).Neutral)
    (g : Grading N) (hg : E.GradingRegular g)
    (hz : ∀ Z, 0 ≤ Z → ∀ i, (E.view Z).d (g.lo i) = 0 ∧ (E.view Z).d (g.hi i) = 0)
    (k : g.I) : (E.cell hg k).EI 0 := by
  have hcell (i Z) (hZ : 0 ≤ Z) : ((E.cell hg i).view Z).Neutral := by
    rw [view_cell _ hZ]
    exact (hn Z hZ).interval (hz Z hZ i).1 (hz Z hZ i).2
  have hf : (E.graded hg).Finite :=
    (finite_pi _).mpr fun i Z hZ => (hcell i Z hZ).finite
  exact EI.factor_neutral (T := E.cell hg) (h.graded hf.usable) (fun i _ => hcell i)

lemma EI.interval_neutral (h : E.EI 0) (hn : ∀ Z, 0 ≤ Z → (E.view Z).Neutral)
    {a b : N} [hab : Fact (a ≤ b)] {ha : E.reg a} {hb : E.reg b}
    (haz : E.d a = 0) (hbz : E.d b = 0) :
    (E.interval ha hb).EI 0 := by
  have hm : Monotone ![a,b] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hab.out
    · contradiction
    · exact le_rfl
  let g : Grading N := .ofFin _ hm
  have hg : E.GradingRegular g := by
    intro i
    change Fin 3 at i
    fin_cases i
    · exact ⟨E.reg_bot,ha⟩
    · exact ⟨ha,hb⟩
    · exact ⟨hb,E.reg_top⟩
  exact cell_ei h hn g hg (by
    intro Z hZ i
    have ha' : (E.view Z).d a = 0 := by rw [E.d_view hZ, haz, Paint.dot_zero_right]
    have hb' : (E.view Z).d b = 0 := by rw [E.d_view hZ, hbz, Paint.dot_zero_right]
    change Fin 3 at i
    fin_cases i
    · exact ⟨(E.view Z).d_bot,ha'⟩
    · exact ⟨ha',hb'⟩
    · exact ⟨hb',(hn Z hZ).top⟩) (1 : Fin 3)

end Interval
end OAI.NumberTheory.BSD.Paints.MatrixDegree

namespace OAI.NumberTheory.BSD.QDegree
open HeckeWeil.AR QHerm Paints Set

variable [GradeTheory] {ι : Type} [Fintype ι] {β : Set.Ioc (0 : ℝ) 1}
    {L : Type*} {M : Type 1} [RankLat L] [RankLat M]
    {D : QDegree ι L} {E : QDegree ι M} {f : L → M}

lemma AsStep.level (h : D.AsStep E f) (he : E.Level β)
    (hb : E.d (f ⊥) = 0) (ht : E.d (f ⊤) = 0) : D.Level β := by
  refine ⟨h.closed he.closed, h.neutral he.neutral hb ht, ?_⟩
  have s := h.scalar (le_refl 0)
  have : Fact (f ⊥ ≤ f ⊤) := ⟨s.mono bot_le⟩
  let F := (E.real β).interval ((h.reg _).mpr D.reg_bot) ((h.reg _).mpr D.reg_top)
  let g (x : L) : Icc (f ⊥) (f ⊤) := ⟨f x,s.mono bot_le,s.mono le_top⟩
  have eg : ShaFiniteness.Embed 1 g :=
    { nonneg := zero_le_one
      top := rfl
      mono := fun _ _ hxy => s.mono hxy
      len_eq := fun x => by
        change len (f x) - len (f ⊥) = _
        rw [s.rank, add_sub_cancel_left, one_mul]
      inf := fun x y => Subtype.ext (s.inf x y) }
  have hf : (D.real β).FullEmbedding F g := by
    apply MatrixDegree.FullEmbedding.mk' eg
    · intro x hx
      have hr : (E.real β).reg (g x) := (h.reg x).mpr hx
      refine ⟨hr, ((E.real β).d_interval hr).trans ?_⟩
      simp only [d_real, g, h.d hx, map_add, add_sub_cancel_left]
    · rintro ⟨y,hyb,hyt⟩ hy
      obtain ⟨x,rfl⟩ := s.convex hyb hyt
      exact ⟨x,(h.reg _).mp hy,rfl⟩
  apply hf.ei_iff.mp
  apply he.ei.interval_neutral
  · intro Z hZ
    rw [view_real E hZ]
    exact he.neutral.scalar _
  · rw [d_real, hb, map_zero]
  · rw [d_real, ht, map_zero]

end OAI.NumberTheory.BSD.QDegree

namespace OAI.NumberTheory.BSD.QChart
open ShaFiniteness Stage Obj Paints

variable [GradeTheory] {ι : Type} [Fintype ι] {β : Set.Ioc (0 : ℝ) 1}
    {G : Stage} [G.Full] {P : Palette G} {D : QChart ι P}
    {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y}

lemma level_of_satMono_range (hf : ∀ z, (D.probe z).SatMono x y f)
    (hy : (D.d y).Level β) (hx : (D.d y).d f.range = 0) :
    (D.d x).Level β :=
  (asStep_map hf).level hy (by rw [Hom.map_bot, QDegree.d_bot]) (by rw [Hom.map_top,hx])

lemma level_of_satMono (hf : ∀ z, (D.probe z).SatMono x y f)
    (hy : (D.d y).Level β) (hx : (D.d x).d ⊤ = 0) :
    (D.d x).Level β := by
  apply level_of_satMono_range hf hy
  rw [← Hom.map_top, (asStep_map hf).d (D.d x).reg_top, Hom.map_bot, QDegree.d_bot,
    zero_add, hx]

lemma level_of_isom {e : P.obj x ≅ₒ P.obj y} (he : ∀ z, (D.probe z).Isom x y e)
    (hy : (D.d y).Level β) :
    (D.d x).Level β :=
  level_of_satMono_range (fun z => (he z).satMono) hy (by rw [Hom.range_eq_top.mpr e.surjective,
    hy.neutral.top])

lemma level_of_strictEpi (hf : ∀ z, (D.probe z).StrictEpi x y f)
    (hx : (D.d x).Level β) (hy : (D.d y).d ⊤ = 0) :
    (D.d y).Level β := by
  have ht : (D.d x).d (f.comap ⊤) = 0 := by rw [Hom.comap_top, hx.neutral.top]
  refine (asStep_comap hf).level hx ?_ ht
  rwa [(asStep_comap hf).d (D.d y).reg_top, hy, add_zero] at ht

end OAI.NumberTheory.BSD.QChart

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness Stage AG AuxGeom Paints
open scoped AuxFast

variable [GradeTheory]

lemma FValid.level_copies
    {ι : Type} [Fintype ι] {G : Stage} [G.Full] {X : G.Obj}
    {β : Set.Ioc (0 : ℝ) 1} {D : QColumn (ι × Fin 2) X}
    {F : LexMod (powChart (ι × Fin 2)) G} {A : F.Rep D.domain}
    (h : FValid β D A) (J : Type) [Fintype J] [DecidableEq J] :
    (D.wd (A.on (VB.pi (fun _ : J => Line.vb 0)))).Level β := by
  obtain ⟨c,hc⟩ := h.base_iso
  let V : J → VB (powChart (ι × Fin 2)).X := fun _ => Line.vb 0
  let e := (F.piIso V).trans (Obj.Iso.pi fun _ => c)
  let s := Sheet.copies X J
  let w : D.Win _ := .full D.domain s
  have hw : (D.wd w).Level β := by
    rw [D.wd_full]
    exact ⟨h.pale.closed s, h.pale.neutral s, h.pale.ei s⟩
  refine QChart.level_of_isom (D := D.win) (x := (A.on (VB.pi V)).expr)
    (y := w.expr) (e := e) (fun z => ?_) hw
  have hw' : (D.win.probe z).IsPi w.expr (fun _ : J => D.port.expr) (.refl _) := by
    rw [D.probe_win]
    exact ((D.probe z).isPi_copies J).full _
  exact ((h.valid z).isPi V).isom_pi hw' (fun _ _ => rfl) (fun _ => hc z)

theorem pureEI : PureEI := by
  constructor
  intro ι _ G _ X β D F A h V n e
  let U := VB.pi (fun _ : Fin n => Line.vb (X := (powChart (ι × Fin 2)).X) 0)
  have hu : (D.wd (A.on U)).Level β := h.level_copies _
  have hv : (D.wd (A.on V)).Level β :=
    QChart.level_of_isom (fun z => (h.valid z).isom_homIso e) hu
  refine ⟨hv.neutral,hv.ei,?_⟩
  intro Y w f hf hz
  have hl := QChart.level_of_satMono_range hf hv hz
  exact ⟨hl.neutral,hl.ei⟩

end OAI.NumberTheory.BSD.C11
