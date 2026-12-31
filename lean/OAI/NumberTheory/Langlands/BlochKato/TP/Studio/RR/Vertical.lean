module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Rescale
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Money

/-!
# Vertical SES transport for all signed systems

We use axial homogeneity of ranks, images and kernels and sheer nesting,
rather than proving exactness of denominator relations as in a more local
obstruction proof. No exchange dependency.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {P : Packets K} {c : Catalog (Profile K) (Pole K)}
  {S T U : Signed P E} {d e : Paint K}

theorem nested_swatch [Clear E S.A] (h : S.OK c)
    (hd : P.Null d) (he : P.Null e) (le : d ≤ e) {D}
    (eq : drift D = tint P d - tint P e) :
    Nested (S.weight d) (swatch h d hd) (S.weight e) (swatch h e he) D where
  lower := (price_swatch h hd).toRect
  upper := (price_swatch h he).toRect
  le B := Pebble.sub_le.mp (h.mono (hd.add (P.null_rect B)) (he.add (P.null_rect B))
    (add_le_add le le_rfl))
  shift := by rw [weight_tint,weight_tint,Weight.atBox,Weight.lift_lift,eq,add_sub_cancel]

private theorem wt (eq : S.t.w = T.t.w) : (S.weight d).w = (T.weight d).w := by
  rw [weight_tint,weight_tint]
  funext i
  rw [Weight.lift_w,Weight.lift_w,eq]

theorem vertical (h : S.OK c) (k : T.OK c) (l : U.OK c)
    (w : S.t.w = T.t.w) (w' : U.t.w = T.t.w)
    {f : S.A → T.A} {g : T.A → U.A}
    (hf : Draws S.stage T.stage f) (hg : Draws T.stage U.stage g)
    (ses : DrawsSES S.bare.W T.bare.W U.bare.W f g) :
    DrawsSES S.stage T.stage U.stage f g := by
  let := h.clear
  let := k.clear
  let := l.clear
  let good d := ∀ B, DrawSES (S.W (d + rect B)) (T.W (d + rect B)) (U.W (d + rect B)) f g
  have base : good 0 := fun B => by rw [zero_add]; exact ses B
  have iff {d e} (hd : P.Null d) (he : P.Null e) (le : d ≤ e) : good d ↔ good e := by
    obtain ⟨D,eq⟩ := drift_surjective (P := Pole K) (tint P d - tint P e)
    exact (nested_swatch h hd he le eq).ses
      (nested_swatch k hd he le eq) (nested_swatch l hd he le eq) (wt w) (wt w')
      (hf.slice hd) (hg.slice hd) (hf.slice he) (hg.slice he)
  rintro ⟨d,hd⟩
  obtain ⟨e,he,o,s⟩ := upper_paint P 0 d
  have atd := (iff hd he s).mpr ((iff P.null_zero he o).mp base) 0
  rw [map_zero,add_zero] at atd
  exact atd

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
