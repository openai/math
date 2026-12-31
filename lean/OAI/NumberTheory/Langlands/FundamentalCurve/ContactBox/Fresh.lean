module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Test

/-!
# Fresh slit by literal erosion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Stage
variable {I : Type} [Fintype I] {w u : Shape I}

/-- Recovering fresh kernel by image on a slice, given linearity
on prefixes in the axis being sliced. -/
lemma Street.Action.fresh {B : Street I} (T : B.Action) (s : u.Slice w) (c : ℝ)
    (h : ∀ t, 0 ≤ t → t ≤ w s.i →
      rk (T.ker w ⊓ (B.b w).axis s.i t) = c * t) :
    B.lift s (T.ker u) = B.lift s ⊥ ⊔ (T.ker w ⊓ B.lift s ⊤) := by
  have hu : u s.i ≤ w s.i := by
    rw [← s.width]; exact (sub_le_self _ s.nonneg).trans s.le
  have e : rk (T.ker u) = c * u s.i := by
    rw [← h _ (u.pos _).le hu, inf_comm]
    exact (T.rk_inf_ker ⟨s.i,0,u s.i,le_rfl,hu,sub_zero _,s.other⟩ rfl).symm
  have low : B.lift s ⊥ ≤ B.lift s (T.ker u) := (B.lift_le_iff s ..).mpr bot_le
  symm
  refine eq_of_le_of_rk_ge (sup_le low ?_) ?_
  · rw [ker, ker, T.pre]
    exact le_inf inf_le_right (inf_le_left.trans ((T.act w).pre_mono bot_le))
  · rw [← sub_le_sub_iff_right (rk (B.lift s ⊥)), sup_comm,
      ← gap_eq, ← show gap (B.lift s (T.ker u)) (B.lift s ⊥) = _ from
        congrArg (rk (B.lift s (T.ker u)) - rk ·) (inf_eq_right.mpr low)]
    rw [(B.fits s).gap_lift, gap, inf_bot_eq, rk_bot, sub_zero, e, gap,
      inf_assoc, inf_eq_right.mpr ((B.lift_le_iff s ..).mpr bot_le), (B.fits s).bot,
      (B.fits s).top, h _ (s.nonneg.trans s.lt.le) s.le,
      h _ s.nonneg (s.lt.le.trans s.le), ← s.width, mul_sub]

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
variable {S : Site K} {i j k : I}

lemma Site.Covers.early {F : Light K} {a b t : ℝ}
    (h : S.Covers a b F) (ht : t ≤ b) : S.Covers a t F := by
  obtain ⟨u,L,q,C,hs,g⟩ := h
  refine ⟨u,L,q,C,hs,fun x hx => ⟨(g x hx).1,le_trans ?_ (g x hx).2⟩⟩
  gcongr
  exact (mul_pos hs.eff (TimeGroup.scale_pos _)).le

variable [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]

omit [CompactSpace K] in
lemma Lab.broad_axis (L : Lab S I) (ne : i ≠ j) {F : Light K}
    (hc : S.Covers (w i) (w j) F) (t) (ht : 0 ≤ t) (hl : t ≤ w j) :
    rk ((L.test i j F).ker w ⊓ (L.B.b w).axis j t) =
      (w.vol / w j / w i * S.cost i j F) * t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  let u := w.set j t ht
  have hu : u j = t := w.set_self ..
  let s : u.Slice w := ⟨j,0,t,le_rfl,hl,by simp [hu],fun _ e => w.set_other _ _ e⟩
  have hn : u i = w i := w.set_other _ _ ne
  have hv : u.vol = w.vol / w j * u j := (div_eq_iff (u.pos j).ne').mp s.vol_div
  rw [inf_comm, show rk _ = _ from (L.test i j F).rk_inf_ker s rfl,
    L.test_rank ne _ (by rw [hu, hn]; exact hc.early hl), hv, hu, hn]
  ring

omit [Fintype I] in
private lemma Rack.kernel_miss {T : Tray K I} (R : Rack T w) (d)
    (hi : T.deck.i d ≠ k) (hj : T.deck.j d ≠ k)
    (t : ℝ) (ht : 0 ≤ t) (hl : t ≤ w k) :
    rk ((R.test d).pre ⊥ ⊓ R.ax k t) = rk ((R.test d).pre ⊥) * (t / w k) := by
  let x := (R.test d).pre ⊥
  have hx : R.Built {k}ᶜ Set.univ x.val := by
    have hc := Set.mem_univ (T.c d)
    exact (R.built_dom Finset.univ (fun _ _ => Set.mem_univ _)).inf
      ((built_rail hc _ _).sup ((built_packet hi hc _).inf
        ((built_packet hj hc _).sup ((built_rail hc _ _).inf .bot))))
  change rk (x.val ⊓ (R.circuit.sys.dom ⊓ R.axis k t)) = rk x.val * _
  rw [← inf_assoc, inf_eq_left.mpr x.le_dom,
    R.basic.product (t' := ∅) disjoint_compl_left (by simp) hx
      (built_axis (Set.mem_singleton _) _), R.basic.rk_axis, max_eq_left ht, min_eq_left hl]

variable {ι : Type} {U : UFrame ι} {V : ι → Tray K I}

lemma Film.miss {R : ∀ n, Rack (V n) w} (X : Film U R) {r}
    (a : Signal U V i j r) (hi : i ≠ k) (hj : j ≠ k)
    (t : ℝ) (ht : 0 ≤ t) (hl : t ≤ w k) :
    rk (X.kernel a ⊓ X.axis k t) = rk (X.kernel a) / w k * t := by
  rw [div_mul_eq_mul_div, mul_div_assoc, kernel, act, X.ker, axis, X.inf_cls]
  refine tendsto_nhds_unique_of_eventuallyEq (X.limit _) ((X.limit _).mul_const _) ?_
  filter_upwards [a.entries] with n h
  obtain ⟨d,e⟩ := h
  rw [e.val, mul_assoc]
  exact congrArg (_ * ·) ((R n).kernel_miss d (e.src.symm ▸ hi) (e.tgt.symm ▸ hj) t ht hl)

namespace Engine

variable [SecondCountableTopology K] [T2Space K] [HasRoll] [U.CI] {E : Engine S}
    {F : Light K} {A : (E.street U V).Mark}

/-- Erode the second axis on a broad box (or a spectator on any
box). Also covers the first axis via reversal. Then the fresh slit
is just the image (intersect top, pass to quotient). -/
theorem IsSlit.image (h : E.IsSlit i j F A) (ne : i ≠ j)
    (c : Catalog U V) (s : u.Slice w)
    (hi : i ≠ s.i)
    (hc : j = s.i → S.Covers (w i) (w j) F) :
    (E.street U V).lift s (A.val u) =
      (E.street U V).lift s ⊥ ⊔ (A.val w ⊓ (E.street U V).lift s ⊤) := by
  rw [h.unique (E.catalog_isSlit c _ _ _) ne]
  let L := E.catalogLab c
  by_cases hj : j = s.i
  · subst j
    exact (L.test i s.i F).fresh s _ (L.broad_axis ne (hc rfl))
  · exact (L.test i j F).fresh s _
      ((E.film U V w).miss (c i j F.ray) hi hj)

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
