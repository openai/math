module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Fresh

/-!
# The fresh slit after repeated erosions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set

variable {I : Type} [Fintype I] {w u : Shape I} {a b a' b' : I → ℝ}

namespace Street

variable (B : Street I)

/-- Top of the rectangular subquotient. -/
def cap (w) (b) := (B.b w).cube.cut (roof b)

/-- Bottom of the rectangular subquotient. -/
def base (w) (a b) := (B.b w).cube.cut (roof b ∩ fan a)

variable {B}

/-- Conclusion of `rectangle`. -/
def Rect (p : B.Include u w) (a b : I → ℝ) : Prop :=
  ∀ s, UpperEvent s → p.f ((B.b u).cube.cut s) =
    (B.b w).cube.cut (roof b ∩ (fan a ∪ inset a s))

lemma Rect.top {p : B.Include u w} (h : Rect p a b) : p.f ⊤ = B.cap w b := by
  simpa [inset, cap] using h _ (.univ)

lemma Rect.bot {p : B.Include u w} (h : Rect p a b) : p.f ⊥ = B.base w a b := by
  simpa [inset, base] using h _ (.empty)

namespace Action

variable (T : B.Action)

/-- Kernel in the rectangular subquotient. -/
def cell (w) (a b) := B.cap w b ⊓ (T.act w).pre (B.base w a b)

lemma cell_ker {p : B.Include u w} (h : Rect p a b) :
    T.cell w a b = p.f (T.ker u) := by
  rw [ker, p.pre, h.top, h.bot, cell]

lemma cell_whole : T.cell w 0 w.size = T.ker w := by
  simp [cell, ker, cap, base, Grid.cut_inter _ (roof_upper _) (fan_upper _),
    cut_roof, cut_fan]

lemma cell_alt : T.cell w a b =
    B.cap w b ⊓ (T.act w).pre ((B.b w).cube.cut (fan a)) := by
  rw [cell, cap, base, Grid.cut_inter _ (roof_upper _) (fan_upper _), LocalLaw.RMap.pre_inf,
    ← inf_assoc, inf_eq_left.mpr ((T.act w).le_pre _)]

/-- Trim top by intersection. -/
lemma cell_prefix (h : b' ≤ b) :
    B.cap w b' ⊓ T.cell w a b = T.cell w a b' := by
  have le : B.cap w b' ≤ B.cap w b := by
    rw [cap, cap, cut_roof, cut_roof]
    exact iInf_mono fun i => (B.b w).mono _ (h i)
  rw [cell_alt, cell_alt, ← inf_assoc, inf_eq_left.mpr le]

private lemma cell_enlarge' {p : B.Include u w}
    (f : ∀ s, UpperEvent s → s ⊆ roof b → p.f ((B.b u).cube.cut s) = (B.b w).cube.cut s) :
    p.f (T.cell u a b) = T.cell w a b := by
  rw [cell, map_inf, p.pre, ← inf_assoc,
    inf_eq_left.mpr (OrderHomClass.monotone p.f le_top), cap, base,
    f _ (roof_upper _) (Subset.refl _),
    f _ ((roof_upper _).inter (fan_upper _)) inter_subset_left]
  rfl

/-- Computing in a larger ambient box (one axis). -/
lemma cell_lift (d : u.Slice w) (hd : d.a = 0) (hb : b d.i ≤ u d.i) :
    B.lift d (T.cell u a b) = T.cell w a b := by
  refine T.cell_enlarge' (p := B.slice d) (fun s hs le => ?_)
  rw [← d.width,hd,sub_zero] at hb
  have f : s ⊆ ray d.i d.b := fun _ hx =>
    le_trans (neg_le_neg hb) (mem_iInter.mp (le hx) d.i)
  have z : d.shift = 0 := by simp [Shape.Slice.shift, hd]
  have h := Brick.fits_cube (B.fits d) hs
  rw [(B.fits d).top, (B.fits d).bot, hd, ← (B.b w).cut d.i d.b,
    ← Grid.cut_inter _ hs (ray_upper ..), inter_eq_self_of_subset_left f] at h
  simpa [z, slice] using h

/-- Computing in a larger ambient box. -/
lemma cell_enlarge {p : B.Include u w} (h : Rect p 0 u.size)
    (hb : b ≤ u.size) :
    p.f (T.cell u a b) = T.cell w a b := by
  refine T.cell_enlarge' (fun s hs le => ?_)
  have g : s ⊆ roof u.size :=
    le.trans (iInter_mono fun i _ => le_trans (neg_le_neg (hb i)))
  rw [h _ hs, show inset 0 s = s by simp [inset], inter_union_distrib_left,
    inter_eq_self_of_subset_right g, Grid.cut_union _ ((roof_upper _).inter (fan_upper _)) hs]
  simp [Grid.cut_inter _ (roof_upper _) (fan_upper _), cut_fan]

lemma cell_erode_at {p : B.Include u w} (h : Rect p a b)
    {k : I} (ha : a ≤ a') (he : ∀ m, m ≠ k → a m = a' m)
    (hf : (T.act u).pre ((B.b u).axis k (a' k - a k)) =
      (B.b u).axis k (a' k - a k) ⊔ T.ker u) :
    T.cell w a' b = B.base w a' b ⊔ T.cell w a b := by
  have axis : p.f ((B.b u).axis k (a' k - a k)) = B.base w a' b := by
    rw [← Brick.cut, h _ (ray_upper ..), base]
    have e : fan a ∪ inset a (ray k (a' k - a k)) = fan a' := by
      ext x
      simp only [fan, inset, ray, mem_union, mem_iUnion, mem_ofPred_eq, Pi.add_apply]
      constructor
      · rintro (⟨i,hi⟩ | h')
        · exact ⟨i,(neg_le_neg (ha i)).trans hi⟩
        · exact ⟨k,by linarith⟩
      · rintro ⟨i,hi⟩
        by_cases g : i = k
        · subst i; right; linarith
        · left; exact ⟨i,by rwa [he _ g]⟩
    rw [e]
  rw [T.cell_ker h, cell, ← axis, ← h.top, ← p.pre, hf, map_sup]

end Action

end Street

namespace Engine

variable {ι K : Type} {U : UFrame ι}
    [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [SecondCountableTopology K] [T2Space K]
    {S : Site K} {V : ι → Tray K I} {E : Engine S}
    [HasRoll] [U.CI]
    {F : Light K} {T : (E.street U V).Action}
    {i j k : I}

/-- In the fresh rectangle after cumulative erosions to `a`, start with
the fresh slit (kernel of any play of profile `F`). Erode further in one
axis: the second with broadness as indicated, or a spectator axis.
In the same presentation, the new fresh slit is the image of the old
one, i.e. summed with the new bottom.
Also erode the first axis by reversing the play.
-/
theorem Play.cell_erode (h : E.Play i j F T) (ne : i ≠ j) (c : Catalog U V)
    (ha : 0 ≤ a) (hb : b ≤ w.size) (hw : ∀ m, a' m < b m)
    (le : a ≤ a') (he : ∀ m, m ≠ k → a m = a' m)
    (hi : i ≠ k) (hc : j = k → S.Covers (b i - a i) (b j - a j) F) :
    T.cell w a' b = (E.street U V).base w a' b ⊔ T.cell w a b := by
  let u : Shape I := ⟨b-a,fun m => sub_pos.mpr ((le m).trans_lt (hw m))⟩
  obtain ⟨p,hp⟩ := (E.street U V).rectangle a b ha hb (u := u) rfl
  refine T.cell_erode_at hp le he ?_
  let s := Shape.Slice.ofInterval u k (a' k - a k) (u k)
    (sub_nonneg.mpr (le _)) le_rfl (sub_lt_sub_right (hw _) _)
  have r := (h.slit c).image ne c s hi hc
  rw [Street.Action.kerMark_val, Street.Action.kerMark_val, Street.Action.ker,
    T.pre, ((E.street U V).fits s).bot, ((E.street U V).fits s).top,
    show s.b = u s.i from rfl, Frame.axis_width, top_inf_eq, inf_top_eq] at r
  exact r

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
