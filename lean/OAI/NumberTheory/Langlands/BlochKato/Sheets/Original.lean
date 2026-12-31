module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Flag

/-!
# Identifying the original poles on a locally split piece
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

variable {s : ℝ} {j : Gap F} {z : PhasePair G p} {u : Nib B} {a : Mappe P ℝ}
  {b : Nib B} {d : Mappe P (Nib B)}

lemma Mappe.original_anti (sp : d.s.Split) (z : PhasePair G p) (s : m.Index) :
    Antitone (d.original z s).val :=
  fun _ _ l => le_of_eq (congrArg _ (sp l).symm)

namespace Glass

lemma haze_bracket (g : Glass F E) (hs : 0 < s) {S : Stencil E}
    {x y : ℝ → S.I → F}
    (h : ∀ i, Haze s j (fun t => x t i) (fun t => y t i)) :
    Haze s j (fun t => g.bracket S (x t)) (fun t => g.bracket S (y t)) := by
  simp only [bracket,row, Set.mem_univ, iSup_pos]
  exact Haze.iSup hs (fun i => (h i).inf hs Haze.refl)

lemma board_trail {g : Glass F E} (f : Clear g j p) (sp : d.s.Split) (s : m.Index)
    (r : ∀ i, Reach j z (d.val i+b) u)
    (e : ∀ i, Nib.foot (d.val i+b) z s.val = (d.val i).foot z s.val) :
    Trail s.val (fun t => j (g.board d b) (g.flag z s.val u (d.original z s) t)) 1 0 := by
  let x (t : ℝ) (i) := coneAt F p s.val (d.val i+b) t
  have w : Trail s.val (fun t => j (g.board d b) (g.bracket d.s (x t))) 1 0 := by
    refine (Trail.area s.pos zero_le_one).transfer ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine (f.tri s.pos (fun i => d.val i + b)
      (fun l => congrArg (fun i => d.val i+b) (sp l)) (t := fun _ => t) monotone_const).trans ?_
    rw [Stencil.avg_const,area,max_eq_right ht,one_mul]
  have h : Haze s.val j (fun t => g.bracket d.s (x t))
      (fun t => g.board d b ⊓ g.flag z s.val u (d.original z s) t) := by
    have ec (t) : g.board d b ⊓ g.flag z s.val u (d.original z s) t =
        g.bracket d.s (fun i => base F (d.val i+b) ⊓
          coneAt F p s.val u (t+(u.foot z s.val - (d.val i).foot z s.val))) :=
      g.bracket_inf sp _ _
    simp only [ec]
    refine g.haze_bracket s.pos (fun i => ?_)
    simpa only [e i] using (r i).deep s.pos f
  exact (h.trail s.pos w).transfer (.of_forall fun _ => (j.inf ..).symm)

end Glass

namespace Off

variable {g : Glass F E} {H : Set (PhasePair G p)}
  (sp : d.s.Split) (o : Off M g m H d b) (w : Atlas R M p)
include sp o w

lemma entrance :
    ∀ᶠ u in atTop, ∀ᵐ z ∂legMeasure G p, z ∈ H → ∀ s : m.Index,
      Entrance (R.j p z) p s.val u M.val (u.foot z s.val - (d.original z s).mean) ∧
      Haze s.val (R.j p z) (anchor M p m z s) (g.pull M z s.val u (d.original z s)) := by
  have hi : ∀ᶠ u in atTop, ∀ i, d.val i+b ≤ u :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  have lo : ∀ᶠ u in atTop, ∀ i, d.val i + -b ≤ u :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  filter_upwards [o.top,hi,lo] with u l hi lo
  filter_upwards [eventually_all.mpr (fun i => w.reach (hi i)),
    eventually_all.mpr (fun i => w.reach (lo i))] with z hi lo hz s
  have f := w.clear g z
  have tr : Trail s.val (fun t => R.j p z M.val (g.flag z s.val u (d.original z s) t)) 1 0 :=
    Trail.squeeze s.pos
      (Glass.board_trail f sp s lo (fun _ => o.foot_lo hz s _))
      (Glass.board_trail f sp s hi (fun _ => o.foot_hi hz s _))
      (.of_forall fun _ => (R.j p z).mono_left o.lo)
      (.of_forall fun _ => (R.j p z).mono_left o.hi)
  refine ⟨Entrance.compare s.pos l g.window (f.flag s.pos (Mappe.original_anti sp ..)) tr, ?_⟩
  refine Haze.of_contact ((w.film z).intrinsic s.pos)
    (tr.transfer (.of_forall fun _ => (R.j p z).inf ..))
    (fun _ => inf_le_left) fun t => (R.j p z).inf_zero.mpr
      ⟨(R.j p z).zero (F.triangle_le ..), ?_⟩
  have le := (F.triangle_mono p s.val t o.hi).trans (g.tri_bracket ..)
  refine (R.j p z).zero_trans ((R.j p z).zero le) (g.null _ (fun i => ?_))
  have v := (hi i).contact s.pos t
  rw [o.foot_hi hz s] at v
  exact v

lemma placed :
    Placed R M g H (m := m) d.original (anchor M p m) := by
  obtain ⟨u,l,h⟩ := (o.top.and (o.entrance sp w)).exists
  apply Placed.single w l
  exact h.mono fun _ t hz s => ⟨Mappe.original_anti sp ..,(t hz s).2⟩

end Off

theorem Atlas.flag (w : Atlas R M p) (g : Glass F E) :
    FlagLaws R M p g where
  original sp h := h.placed sp w
  flag l := by
    filter_upwards [w.reach l] with z r s hs _ _ a
    exact r.flag hs (w.clear g z) a
  hull u {x d} lo _ := by
    obtain ⟨e,ed,eu⟩ : ∃ e, e ≤ d ∧ e ≤ u := by
      obtain ⟨v,h,k⟩ := exists_ge_ge (-d) (-u)
      exact ⟨-v,by simpa using neg_le_neg h,by simpa using neg_le_neg k⟩
    have ex := (base_mono F ed).trans lo
    filter_upwards [w.reach eu] with z r s hs _ a y h b hb
    let f := g.flag z s u a
    let C t := coneAt F p s u (t+b)
    let A t := x ⊓ f t ⊔ C t
    have k : A ≤ f := fun _ =>
      sup_le inf_le_right (g.cone_le fun i => add_le_add le_rfl (hb i))
    have v : Window p s u A :=
      let ⟨_,c,h⟩ := (g.window : Window p s u f)
      ⟨b,c,fun t => ⟨le_sup_right,(k t).trans (h t).2⟩⟩
    have bot : Thin s (R.j p z) f A :=
      (clip_iff r hs ex g.window v).mp <| Thin.le fun _ =>
        le_inf inf_le_left le_sup_left
    have err := h.sup hs (C := C) Haze.refl
    exact ⟨err.1.trans hs (Thin.le k), bot.trans hs err.2⟩
  faithful l _ nn dv := by
    filter_upwards [w.reach dv, w.reach nn] with z r t s hs _ _ _ _ h k
    exact faithful r t l hs (w.clear g z) h k

end OAI.NumberTheory.Langlands.BlochKato.Sheets
