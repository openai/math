module

public import OAI.NumberTheory.BSD.C11.C.Lift.Uncenters
public import OAI.NumberTheory.BSD.Prob.Label.StageDefs
public import OAI.NumberTheory.BSD.C09.Chart.WindowOps
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.Cat.Form.ChartOps

/-!
# Central shift of a degree chart

Central shifts do not change integral maps or strictness. They remain
central shifts after extending to windows.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR ShaFiniteness Stage Obj MeasureTheory

variable {α : Type*} [MeasurableSpace α] {g : α → ℝ}

namespace Degree.Uncenters

variable {L : Type*} [RankLat L] {D E : Degree L} {x : Label L α}
variable (h : D.Uncenters E x g)
include h

lemma reg_iff (u : L) : E.reg u ↔ D.reg u := by rw [h.reg]

lemma integrable_massOn (u : L) : Integrable g (x.massOn u) :=
  h.integrable.mono_measure (x.massOn_le u)

lemma d_top : E.d ⊤ = D.d ⊤ + ∫ a, g a ∂x.mass := by
  rw [h.d D.reg_top, Label.massOn_top]

lemma splits_iff (p : Cell L) : E.Splits p ↔ D.Splits p := by
  rw [Degree.splits_iff, Degree.splits_iff, h.reg]
  refine and_congr_right fun hy => and_congr_right fun hn => ?_
  rw [h.d hy, h.d hn, h.d D.reg_top, add_add_add_comm,
    ← integral_add_measure (h.integrable_massOn _) (h.integrable_massOn _),
    ← Label.massOn_sup (h.preserves hy) (h.preserves hn) p.inf_eq_bot, p.sup_eq_top,
    add_left_inj]

lemma symm : E.Uncenters D x (fun a => - g a) where
  central := fun s => ⟨(h.splits_iff _).mpr (h.central s).splits,
    fun _ hu => (h.central s).preserves ((h.reg_iff _).mp hu)⟩
  integrable := h.integrable.neg
  reg := h.reg.symm
  d hu := by rw [integral_neg, h.d ((h.reg_iff _).mp hu), add_neg_cancel_right]

end Degree.Uncenters

variable {C : Stage} [C.Full] {P : Palette C}

namespace Chart

variable {D E : Chart P} {a b : P.Expr} {f : P.obj a ⟶ₒ P.obj b}

lemma SatMono.central {p : Cell (P.obj a).Cut} {q : Cell (P.obj b).Cut}
    (hf : D.SatMono a b f) (hi : p.Intertwines f q) (hq : (D.d b).Central q) :
    (D.d a).Central p := by
  constructor
  · rw [Degree.Splits, ← hf.extd_map, ← hf.extd_map, ← hf.extd_map, Hom.map_top,
      hi.map_yes, show f.map p.no = f.range ⊓ q.no from hi.compl.map_yes]
    exact (hq.splits.extd_eq hi.preserves_range).symm
  · intro u hu
    simpa [Hom.comap_map_of_injective hf.injective] using
      hi.preserves_comap (hq.preserves (hf.reg_map.mpr hu))

lemma StrictEpi.central {p : Cell (P.obj a).Cut} {q : Cell (P.obj b).Cut}
    (hf : D.StrictEpi a b f) (hi : p.Intertwines f q) (hp : (D.d a).Central p) :
    (D.d b).Central q := by
  constructor
  · apply le_antisymm
    · simpa [q.inf_eq_bot,q.sup_eq_top] using (D.d b).supermod_extd q.yes q.no
    · have h := add_le_add (hf.integral.le_ker_add p.yes) (hf.integral.le_ker_add p.no)
      rw [hi.map_yes, show f.map p.no = f.range ⊓ q.no from hi.compl.map_yes,
        Hom.range_eq_top.mpr hf.surjective, top_inf_eq, top_inf_eq, hp.splits, hf.eq,
        add_add_add_comm, inf_comm p.yes, inf_comm p.no,
        ← hp.splits.extd_eq hi.preserves_ker] at h
      exact WithBot.le_of_add_le_add_left ((Degree.extd_ne_bot _).mpr hf.integral.reg_ker) h
  · intro v hv
    simpa [Hom.map_comap_of_surjective hf.surjective] using
      hi.preserves_map (hp.preserves (hf.reg_comap.mpr hv))

variable {x : Label (P.obj a).Cut α} {y : Label (P.obj b).Cut α}

lemma SatMono.uncenters (hf : D.SatMono a b f) (hf' : E.SatMono a b f)
    (hi : x.Intertwines f y) (h : (D.d b).Uncenters (E.d b) y g) :
    (D.d a).Uncenters (E.d a) x g where
  central s := hf.central (hi.cell s) (h.central s)
  integrable := h.integrable.mono_measure (hi.mass_le_mono hf.injective)
  reg := by
    ext u
    rw [← hf.reg_map, ← hf'.reg_map, h.reg]
  d {u} hu := by
    have hv := hf.reg_map.mpr hu
    have hp := hi.preserves_comap (h.preserves hv)
    rw [Hom.comap_map_of_injective hf.injective] at hp
    rw [← hf'.d_map, h.d hv, hf.d_map, hi.massOn hp, Hom.ker_eq_bot.mpr hf.injective,
      Label.massBetween_bot]

lemma StrictEpi.uncenters (hf : D.StrictEpi a b f) (hf' : E.StrictEpi a b f)
    (hi : x.Intertwines f y) (h : (D.d a).Uncenters (E.d a) x g) :
    (D.d b).Uncenters (E.d b) y g where
  central s := hf.central (hi.cell s) (h.central s)
  integrable := h.integrable.mono_measure (hi.mass_le_epi hf.surjective)
  reg := by
    ext v
    rw [← hf.reg_comap, ← hf'.reg_comap, h.reg]
  d {v} hv := by
    have hu := hf.reg_comap.mpr hv
    have eqn := Label.massBetween_add hi.preserves_ker (h.preserves hu)
    rw [← hi.massOn (h.preserves hu), Hom.map_comap_of_surjective hf.surjective,
      inf_eq_right.mpr (f.ker_le_comap _), add_comm] at eqn
    apply add_left_cancel (a := (E.d a).d f.ker)
    rw [← hf'.d_comap (hf'.reg_comap.mp ((h.reg_iff _).mpr hu)), h.d hu,
      hf.d_comap hv, h.d hf.integral.reg_ker, ← eqn,
      integral_add_measure (h.integrable_massOn _)
        (h.integrable.mono_measure ((y.massOn_le v).trans (hi.mass_le_epi hf.surjective))),
      add_add_add_comm]

structure Uncenters (D E : Chart P) (z : ∀ a : P.Expr, Label (P.obj a).Cut α)
    (g : α → ℝ) : Prop where
  val (a : P.Expr) : (D.d a).Uncenters (E.d a) (z a) g
  fst (a b : P.Expr) : (z (P.pair a b)).Intertwines (P.fst a b) (z a)
  snd (a b : P.Expr) : (z (P.pair a b)).Intertwines (P.snd a b) (z b)

namespace Uncenters

variable {z : ∀ a : P.Expr, Label (P.obj a).Cut α} (h : D.Uncenters E z g)
include h

lemma symm : E.Uncenters D z (fun a => - g a) :=
  ⟨fun a => (h.val a).symm,h.fst,h.snd⟩

lemma domain : E.domain = D.domain :=
  Palette.Domain.ext (fun _ => (h.val _).reg_iff)

lemma rational : E.Rational a b f ↔ D.Rational a b f :=
  (h.val _).reg_iff (P.graph a b f)

lemma intertwines (hf : D.Rational a b f) : (z a).Intertwines f (z b) := by
  rw [Label.intertwines_iff_proj]
  intro s hs
  have hp := Label.preserves_iff_proj.mp ((h.val _).preserves (u := P.graph a b f) hf) s hs
  ext v
  have hg : P.pack a b v (f v) ∈ P.graph a b f := by simp
  have hm := hp (Hom.mem_map.mpr ⟨_,hg,rfl⟩)
  rw [P.mem_graph, ← Hom.comp_apply (P.fst a b), (h.fst a b).square, Hom.comp_apply,
    ← Hom.comp_apply (P.snd a b), (h.snd a b).square, Hom.comp_apply,
    P.fst_pack, P.snd_pack] at hm
  exact hm

lemma massOn_graph (hf : D.Rational a b f) :
    (z (P.pair a b)).massOn (P.graph a b f) = (z a).mass := by
  have ht : (P.fst a b).map (P.graph a b f) = ⊤ := top_unique (fun v _ =>
    Hom.mem_map.mpr ⟨P.pack a b v (f v),by simp,P.fst_pack ..⟩)
  have hd : P.graph a b f ⊓ (P.fst a b).ker = ⊥ := by
    apply bot_unique
    intro p
    induction p using P.pairInduction with
    | mk v w =>
      simp only [Cut.mem_inf, P.mem_graph, Hom.mem_ker, P.fst_pack, P.snd_pack]
      rintro ⟨rfl,rfl⟩
      simp
  rw [← Label.massOn_top, ← ht, (h.fst a b).massOn ((h.val _).preserves (u := P.graph a b f) hf),
    Label.massBetween, hd, Label.massOn_bot, Measure.sub_zero]

lemma pole : E.pole a b f = D.pole a b f := by
  by_cases hf : D.Rational a b f
  · rw [(h.rational.mpr hf).pole_eq, hf.pole_eq]
    congr 1
    rw [poleOn, poleOn, graphOn_top]
    change _ - (E.d _).d (P.graph a b f) = _ - (D.d _).d (P.graph a b f)
    rw [(h.val _).d_top, (h.val _).d (u := P.graph a b f) hf,
      h.massOn_graph hf, add_sub_add_right_eq_sub]
  · rw [(E.pole_eq_top ..).mpr (mt h.rational.mp hf), (D.pole_eq_top ..).mpr hf]

lemma integral : E.Integral a b f ↔ D.Integral a b f := by
  rw [← pole_eq_zero, h.pole, pole_eq_zero]

lemma toSatMono (hf : D.SatMono a b f) : E.SatMono a b f := by
  refine (h.integral.mpr hf.integral).satMono_of_le hf.injective (le_of_eq ?_)
  rw [(h.val _).d_top, (h.val _).d hf.integral.reg_range,
    (h.intertwines hf.integral.rational).mass_mono hf.injective, hf.d_eq]

lemma satMono : E.SatMono a b f ↔ D.SatMono a b f :=
  ⟨h.symm.toSatMono, h.toSatMono⟩

lemma toStrictEpi (hf : D.StrictEpi a b f) : E.StrictEpi a b f := by
  refine (h.integral.mpr hf.integral).strictEpi_of_le hf.surjective (le_of_eq ?_)
  rw [(h.val _).d hf.integral.reg_ker, (h.val _).d_top, (h.val _).d_top,
    add_add_add_comm, ← hf.d_eq,
    ← integral_add_measure ((h.val _).integrable_massOn _) (h.val _).integrable,
    (h.intertwines hf.integral.rational).mass_add_epi hf.surjective]

lemma strictEpi : E.StrictEpi a b f ↔ D.StrictEpi a b f :=
  ⟨h.symm.toStrictEpi, h.toStrictEpi⟩

lemma isom {e : P.obj a ≅ₒ P.obj b} : E.Isom a b e ↔ D.Isom a b e :=
  ⟨fun he => (h.satMono.mp he.satMono).isom, fun he => (h.satMono.mpr he.satMono).isom⟩

end Uncenters
end Chart

namespace Label

variable {A B X Y : C.Obj}

def subquot (x : Label A.Cut α) (q : A.Subquot X) : Label X.Cut α :=
  (x.viaMono q.incl q.incl_injective).viaEpi q.proj q.proj_surjective

lemma subquot_span {x : Label A.Cut α} {q : A.Subquot X}
    (hb : x.Preserves (q.pull ⊥)) (ht : x.Preserves (q.pull ⊤)) :
    (x.viaMono q.incl q.incl_injective).Intertwines q.incl x ∧
    (x.viaMono q.incl q.incl_injective).Intertwines q.proj (x.subquot q) := by
  rw [Subquot.pull, Hom.comap_top, Hom.map_top] at ht
  have hi := ht.viaMono q.incl_injective
  rw [Subquot.pull, Hom.comap_bot] at hb
  have hp := hi.preserves_comap hb
  rw [Hom.comap_map_of_injective q.incl_injective] at hp
  exact ⟨hi,hp.viaEpi q.proj_surjective⟩

private lemma subquot_sq {x : Label A.Cut α} {q : A.Subquot X}
    (hb : x.Preserves (q.pull ⊥)) (ht : x.Preserves (q.pull ⊤)) (s : Set α) :
    q.Sq q (x.proj s) ((x.subquot q).proj s) := by
  obtain ⟨hi,hp⟩ := subquot_span hb ht
  rintro a v hr
  obtain ⟨z,rfl,rfl⟩ := q.r_iff.mp hr
  rw [← Hom.comp_apply, ← hi.square, ← Hom.comp_apply _ q.proj, ← hp.square]
  exact q.incl_proj _

lemma Intertwines.subquot {x : Label A.Cut α} {y : Label B.Cut α}
    {q : A.Subquot X} {p : B.Subquot Y} {f : A ⟶ₒ B} {g' : X ⟶ₒ Y}
    (h : x.Intertwines f y) (hs : q.Sq p f g')
    (hb : x.Preserves (q.pull ⊥)) (ht : x.Preserves (q.pull ⊤))
    (hb' : y.Preserves (p.pull ⊥)) (ht' : y.Preserves (p.pull ⊤)) :
    (x.subquot q).Intertwines g' (y.subquot p) := by
  rw [intertwines_iff_proj]
  intro s _
  ext v
  obtain ⟨a,ha⟩ := q.cover.hit v
  refine p.cover.unique (hs (subquot_sq hb ht s ha)) ?_
  rw [← Hom.comp_apply, h.square]
  exact subquot_sq hb' ht' s (hs ha)

@[simp] lemma subquot_refl (x : Label A.Cut α) : x.subquot (.refl A) = x := by
  apply Label.ext
  intro s hs
  rw [← range_proj, ← range_proj]
  congr 1
  ext v
  exact Eq.symm (Subquot.refl_r.mp (subquot_sq (by simp) (by simp) s rfl))

def window {R : P.Domain} (z : ∀ a, Label (P.obj a).Cut α)
    (w : R.Win X) : Label X.Cut α :=
  (z w.x).subquot w.q

@[simp] lemma window_full (R : P.Domain) (z : ∀ a, Label (P.obj a).Cut α) (a) :
    window z (.full R a) = z a :=
  (z a).subquot_refl

end Label

namespace Chart.Uncenters

variable {D E : Chart P} {R : P.Domain} {z : ∀ a : P.Expr, Label (P.obj a).Cut α}
  (h : D.Uncenters E z g) (hd : R ≤ D.domain) (he : R ≤ E.domain)
  {X Y : C.Obj}
include h hd

private lemma pres_bot (w : R.Win X) : (z w.x).Preserves (w.q.pull ⊥) :=
  (h.val _).preserves (hd _ _ w.bot)

private lemma pres_top (w : R.Win X) : (z w.x).Preserves (w.q.pull ⊤) :=
  (h.val _).preserves (hd _ _ w.top)

lemma window (w : R.Win X) :
    (D.window hd w).Uncenters (E.window he w) (Label.window z w) g := by
  obtain ⟨hi,hp⟩ := Label.subquot_span (h.pres_bot hd w) (h.pres_top hd w)
  refine (D.strictEpi_span hd w).uncenters (E.strictEpi_span he w) hp
    ((D.satMono_span hd w).uncenters (E.satMono_span he w) hi ?_)
  rw [windows_d, windows_d, window_full, window_full]
  exact h.val _

lemma window_intertwines_of_sq {w : R.Win X} {v : R.Win Y}
    {f : P.obj w.x ⟶ₒ P.obj v.x} {g' : X ⟶ₒ Y}
    (hf : (z w.x).Intertwines f (z v.x)) (hs : w.q.Sq v.q f g') :
    (Label.window z w).Intertwines g' (Label.window z v) :=
  hf.subquot hs (h.pres_bot hd w) (h.pres_top hd w) (h.pres_bot hd v) (h.pres_top hd v)

lemma windows :
    (D.windows hd).Uncenters (E.windows he) (fun a => Label.window z a.2) g where
  val a := h.window hd he a.2
  fst a b := h.window_intertwines_of_sq hd (w := a.2.pair b.2) (h.fst _ _)
    (fun _ _ hr => ((a.2.pair_r b.2).mp hr).1)
  snd a b := h.window_intertwines_of_sq hd (w := a.2.pair b.2) (h.snd _ _)
    (fun _ _ hr => ((a.2.pair_r b.2).mp hr).2)

end Chart.Uncenters
end OAI.NumberTheory.BSD
