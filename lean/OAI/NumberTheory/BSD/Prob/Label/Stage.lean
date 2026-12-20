module

public import OAI.NumberTheory.BSD.Prob.Label.Proj
public import OAI.NumberTheory.BSD.Prob.Label.Construct

/-!
# Labeled objects and exact sequences

Induced label on subobject or quotient exists iff the corresponding
cut is preserved; then unique and events transported via
`comap` resp. `map`. Restriction to intervals follows.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {C : ShaFiniteness.Stage} [C.Full] {X Y Z : C.Obj}
variable {f : X ⟶ₒ Y}

namespace Cell

variable {p : Cell X.Cut} {q : Cell Y.Cut}

lemma Preserves.isCompl_comap (h : q.Preserves f.range) (hf : Function.Injective f) :
    IsCompl (f.comap q.yes) (f.comap q.no) := by
  apply IsCompl.of_eq
  · rw [← f.comap_inf, q.inf_eq_bot, f.comap_bot, Hom.ker_eq_bot.mpr hf]
  · rw [← Hom.comap_map_of_injective hf (f.comap _ ⊔ f.comap _), f.map_sup,
      f.map_comap, f.map_comap, h]
    exact Hom.comap_map_of_injective hf ⊤

lemma Preserves.isCompl_map (h : p.Preserves f.ker) (hf : Function.Surjective f) :
    IsCompl (f.map p.yes) (f.map p.no) := by
  apply IsCompl.of_eq
  · rw [← Hom.map_comap_of_surjective hf (f.map _ ⊓ f.map _), f.comap_inf,
      f.comap_map, f.comap_map, preserves_dual.mp h]
    exact Hom.map_comap_of_surjective hf ⊥
  · rw [← f.map_sup, p.sup_eq_top, f.map_top, Hom.range_eq_top.mpr hf]

lemma Preserves.intertwines_comap (h : q.Preserves f.range) (hf : Function.Injective f) :
    (q.push f.comap).Intertwines f q := by
  rw [Intertwines, yes_push (h.isCompl_comap hf), no_push (h.isCompl_comap hf)]
  exact ⟨f.gc.l_u_le _, f.gc.l_u_le _⟩

lemma Preserves.intertwines_map (h : p.Preserves f.ker) (hf : Function.Surjective f) :
    p.Intertwines f (p.push f.map) := by
  rw [Intertwines, yes_push (h.isCompl_map hf), no_push (h.isCompl_map hf)]
  exact ⟨le_rfl,le_rfl⟩

lemma Intertwines.eq_comap (h : p.Intertwines f q) (hf : Function.Injective f) :
    p = q.push f.comap := by
  have hy := h.comap_yes
  have hn : f.comap q.no = f.ker ⊔ p.no := h.compl.comap_yes
  rw [Hom.ker_eq_bot.mpr hf, bot_sup_eq] at hy hn
  rw [push, hy, hn, split_yes_no]

lemma Intertwines.eq_map (h : p.Intertwines f q) (hf : Function.Surjective f) :
    q = p.push f.map := by
  have hy := h.map_yes
  have hn : f.map p.no = f.range ⊓ q.no := h.compl.map_yes
  rw [Hom.range_eq_top.mpr hf, top_inf_eq] at hy hn
  rw [push, hy, hn, split_yes_no]

lemma Intertwines.comm_of_injective {p' : Cell X.Cut} {q' : Cell Y.Cut}
    (h : p.Intertwines f q) (h' : p'.Intertwines f q') (hf : Function.Injective f)
    (hc : q.Comm q') : p.Comm p' := by
  rw [h'.eq_comap hf, Comm, yes_push (h'.preserves_range.isCompl_comap hf),
    no_push (h'.preserves_range.isCompl_comap hf)]
  exact ⟨h.preserves_comap hc.1, h.preserves_comap hc.2⟩

lemma Intertwines.comm_of_surjective {p' : Cell X.Cut} {q' : Cell Y.Cut}
    (h : p.Intertwines f q) (h' : p'.Intertwines f q') (hf : Function.Surjective f)
    (hc : p.Comm p') : q.Comm q' := by
  rw [h'.eq_map hf, Comm, yes_push (h'.preserves_ker.isCompl_map hf),
    no_push (h'.preserves_ker.isCompl_map hf)]
  exact ⟨h.preserves_map hc.1, h.preserves_map hc.2⟩

end Cell

namespace Label

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {x : Label X.Cut α} {y : Label Y.Cut α} {z : Label Z.Cut α}

lemma intertwines_iff_mono (hf : Function.Injective f) :
    x.Intertwines f y ↔ y.Push f.comap x := by
  constructor
  · intro h s _
    rw [h.comap_ev, Hom.ker_eq_bot.mpr hf, bot_sup_eq]
  · intro h s _
    rw [h.ev]
    exact f.gc.l_u_le _

lemma intertwines_iff_epi (hf : Function.Surjective f) :
    x.Intertwines f y ↔ x.Push f.map y := by
  constructor
  · intro h s _
    rw [h.map_ev, Hom.range_eq_top.mpr hf, top_inf_eq]
  · intro h s _
    exact (h.ev s).ge

lemma Intertwines.push_mono (h : x.Intertwines f y) (hf : Function.Injective f) :
    y.Push f.comap x := (intertwines_iff_mono hf).mp h

lemma Intertwines.push_epi (h : x.Intertwines f y) (hf : Function.Surjective f) :
    x.Push f.map y := (intertwines_iff_epi hf).mp h

lemma Intertwines.eq_viaMono (h : x.Intertwines f y) (hf : Function.Injective f) :
    x = y.viaMono f hf := (h.push_mono hf).eq_push'

lemma Intertwines.eq_viaEpi (h : x.Intertwines f y) (hf : Function.Surjective f) :
    y = x.viaEpi f hf := (h.push_epi hf).eq_push'

lemma Intertwines.unique_mono (h : x.Intertwines f y) {x' : Label X.Cut α}
    (h' : x'.Intertwines f y) (hf : Function.Injective f) : x = x' :=
  (h.push_mono hf).unique (h'.push_mono hf)

lemma Intertwines.unique_epi (h : x.Intertwines f y) {y' : Label Y.Cut α}
    (h' : x.Intertwines f y') (hf : Function.Surjective f) : y = y' :=
  (h.push_epi hf).unique (h'.push_epi hf)

lemma Preserves.viaMono (h : y.Preserves f.range) (hf : Function.Injective f) :
    (y.viaMono f hf).Intertwines f y := by
  apply (intertwines_iff_mono hf).mpr
  apply push'_spec
  obtain ⟨x,_,hx⟩ := exists_ev_mass (fun s => f.comap (y.ev s)) (y.massOn f.range)
    (by simp)
    (fun _ _ _ _ hs => f.comap_mono (y.ev_mono hs))
    (fun s hs => by rw [← y.no_cell hs]; exact (h s).isCompl_comap hf)
    (fun s _ => by rw [h.massOn_apply, ← f.map_comap, Hom.len_map_of_injective hf])
  exact ⟨x,hx⟩

lemma Preserves.viaEpi (h : x.Preserves f.ker) (hf : Function.Surjective f) :
    x.Intertwines f (x.viaEpi f hf) := by
  apply (intertwines_iff_epi hf).mpr
  apply push'_spec
  obtain ⟨y,_,hy⟩ := exists_ev_mass (fun s => f.map (x.ev s)) (x.massBetween f.ker ⊤)
    (by simp [Hom.range_eq_top.mpr hf])
    (fun _ _ _ _ hs => f.map_mono (x.ev_mono hs))
    (fun s hs => by rw [← x.no_cell hs]; exact (h s).isCompl_map hf)
    (fun s _ => by rw [massBetween_apply h x.preserves_top, top_inf_eq, f.len_map])
  exact ⟨y,hy⟩

lemma Intertwines.massBetween (h : x.Intertwines f y) {d : Y.Cut} {n : X.Cut}
    (hd : y.Preserves d) (hn : x.Preserves n) :
    y.massBetween d (f.map n) = x.massBetween (f.comap d) n := by
  ext s
  have he : f.map (n ⊓ x.ev s) = f.map n ⊓ y.ev s :=
    (h.cell s).map_inf_yes (hn s)
  rw [massBetween_apply hd (h.preserves_map hn),
    massBetween_apply (h.preserves_comap hd) hn, ← he, f.gap_map]

lemma Intertwines.massOn (h : x.Intertwines f y) {n : X.Cut} (hn : x.Preserves n) :
    y.massOn (f.map n) = x.massBetween f.ker n := by
  simpa using h.massBetween y.preserves_bot hn

lemma Intertwines.mass_range (h : x.Intertwines f y) :
    y.massOn f.range = x.mass - x.massOn f.ker :=
  (h.massOn x.preserves_top).trans (x.massBetween_top f.ker)

lemma Intertwines.mass_mono (h : x.Intertwines f y) (hf : Function.Injective f) :
    x.mass = y.massOn f.range := by simp [h.mass_range, Hom.ker_eq_bot.mpr hf]

lemma Intertwines.mass_epi (h : x.Intertwines f y) (hf : Function.Surjective f) :
    y.mass = x.mass - x.massOn f.ker := by
  simpa [Hom.range_eq_top.mpr hf] using h.mass_range

lemma Intertwines.mass_add_epi (h : x.Intertwines f y) (hf : Function.Surjective f) :
    x.massOn f.ker + y.mass = x.mass := by
  rw [h.mass_epi hf, add_comm]
  exact Measure.sub_add_cancel_of_le (x.massOn_le _)

lemma Intertwines.mass_le_mono (h : x.Intertwines f y) (hf : Function.Injective f) :
    x.mass ≤ y.mass := by rw [h.mass_mono hf]; exact y.massOn_le _

lemma Intertwines.mass_le_epi (h : x.Intertwines f y) (hf : Function.Surjective f) :
    y.mass ≤ x.mass := by rw [h.mass_epi hf]; exact Measure.sub_le

lemma Intertwines.mass_exact (h : x.Intertwines f y)
    {g : Y ⟶ₒ Z} (k : y.Intertwines g z)
    (hf : Function.Injective f) (hfg : f.range = g.ker) (hg : Function.Surjective g) :
    x.mass + z.mass = y.mass := by
  rw [h.mass_mono hf, hfg, k.mass_add_epi hg]

lemma Intertwines.comm_of_injective (h : x.Intertwines f y)
    {x' : Label X.Cut β} {y' : Label Y.Cut β}
    (h' : x'.Intertwines f y') (hf : Function.Injective f)
    (hc : y.Comm y') : x.Comm x' :=
  fun s t => (h.cell s).comm_of_injective (h'.cell t) hf (hc s t)

lemma Intertwines.comm_of_surjective (h : x.Intertwines f y)
    {x' : Label X.Cut β} {y' : Label Y.Cut β}
    (h' : x'.Intertwines f y') (hf : Function.Surjective f)
    (hc : x.Comm x') : y.Comm y' :=
  fun s t => (h.cell s).comm_of_surjective (h'.cell t) hf (hc s t)

lemma Intertwines.cancel_mono {g : Y ⟶ₒ Z} (h : y.Intertwines g z)
    (hg : Function.Injective g) (hx : x.Intertwines (g.comp f) z) :
    x.Intertwines f y := by
  intro s _
  rw [(h.push_mono hg).ev, ← Hom.gc _ _ _, ← Hom.comp_map]
  exact hx.ev s

lemma Intertwines.cancel_epi (h : x.Intertwines f y) (hf : Function.Surjective f)
    {g : Y ⟶ₒ Z} (hz : x.Intertwines (g.comp f) z) :
    y.Intertwines g z := by
  intro s _
  rw [(h.push_epi hf).ev, ← Hom.comp_map]
  exact hz.ev s

lemma Intertwines.iso_symm {e : X ≅ₒ Y} (h : x.Intertwines e.hom y) :
    y.Intertwines e.symm.hom x :=
  h.cancel_epi e.surjective (by
    have he : e.symm.hom.comp e.hom = X.id := Hom.ext e.symm_apply_apply
    rw [he]; exact intertwines_id x)

variable {u : X.Cut} {v : Y.Cut}

lemma Preserves.incl (hu : x.Preserves u) : (x.sub u).Intertwines u.incl x :=
  (show x.Preserves u.incl.range by simpa).viaMono u.incl_injective

lemma Preserves.proj (hu : x.Preserves u) : x.Intertwines u.proj (x.quot u) :=
  (show x.Preserves u.proj.ker by simpa).viaEpi u.proj_surjective

lemma Preserves.sub (hu : x.Preserves u) : x.Push u.incl.comap (x.sub u) :=
  hu.incl.push_mono u.incl_injective

lemma Preserves.quot (hu : x.Preserves u) : x.Push u.proj.map (x.quot u) :=
  hu.proj.push_epi u.proj_surjective

lemma Preserves.mass_sub (hu : x.Preserves u) : (x.sub u).mass = x.massOn u := by
  simpa using hu.incl.mass_mono u.incl_injective

lemma Preserves.mass_quot (hu : x.Preserves u) : (x.quot u).mass = x.mass - x.massOn u := by
  simpa using hu.proj.mass_epi u.proj_surjective

lemma Preserves.mass_sub_add (hu : x.Preserves u) :
    (x.sub u).mass + (x.quot u).mass = x.mass :=
  hu.incl.mass_exact hu.proj u.incl_injective (by simp) u.proj_surjective

lemma Intertwines.subMap (h : x.Intertwines f y)
    (hu : x.Preserves u) (hv : y.Preserves v) (hf : f.map u ≤ v) :
    (x.sub u).Intertwines (f.subMap u v hf) (y.sub v) :=
  hv.incl.cancel_mono v.incl_injective (by
    have he : v.incl.comp (f.subMap u v hf) = f.comp u.incl := Hom.ext (f.incl_subMap u v hf)
    rw [he]; exact h.comp hu.incl)

lemma Intertwines.quotMap (h : x.Intertwines f y)
    (hu : x.Preserves u) (hv : y.Preserves v) (hf : f.map u ≤ v) :
    (x.quot u).Intertwines (f.quotMap u v hf) (y.quot v) :=
  hu.proj.cancel_epi u.proj_surjective (by
    have he : (f.quotMap u v hf).comp u.proj = v.proj.comp f := Hom.ext (f.quotMap_proj u v hf)
    rw [he]; exact hv.proj.comp h)

variable {d n : X.Cut} {e m : Y.Cut}

lemma Preserves.quot_preserves (hd : x.Preserves d) (hn : x.Preserves n) :
    (x.quot d).Preserves (d.proj.map n) :=
  hd.proj.preserves_map hn

lemma Preserves.interval (hd : x.Preserves d) (hn : x.Preserves n) :
    x.Push ((d.proj.map n).incl.comap ∘ d.proj.map) (x.interval d n) :=
  hd.quot.trans (hd.quot_preserves hn).sub

lemma Preserves.interval_incl (hd : x.Preserves d) (hn : x.Preserves n) :
    (x.interval d n).Intertwines (d.proj.map n).incl (x.quot d) :=
  (hd.quot_preserves hn).incl

lemma Preserves.cls (hd : x.Preserves d) (hn : x.Preserves n) :
    (x.sub n).Intertwines (d.cls n) (x.interval d n) :=
  hd.proj.subMap hn (hd.quot_preserves hn) le_rfl

lemma Preserves.mass_interval (hd : x.Preserves d) (hn : x.Preserves n) :
    (x.interval d n).mass = x.massBetween d n := by
  rw [Label.interval, (hd.quot_preserves hn).mass_sub, hd.proj.massOn hn, d.ker_proj]

lemma Intertwines.intervalMap (h : x.Intertwines f y)
    (hd : x.Preserves d) (hn : x.Preserves n) (he : y.Preserves e) (hm : y.Preserves m)
    (hfd : f.map d ≤ e) (hfn : f.map n ≤ m) :
    (x.interval d n).Intertwines (f.intervalMap d n e m hfd hfn) (y.interval e m) := by
  unfold Label.interval Hom.intervalMap
  exact (h.quotMap hd he hfd).subMap (hd.quot_preserves hn) (he.quot_preserves hm) _

lemma Comm.viaMono {y' : Label Y.Cut β} (h : y.Comm y') (hf : Function.Injective f)
    (hy : y.Preserves f.range) (hy' : y'.Preserves f.range) :
    (y.viaMono f hf).Comm (y'.viaMono f hf) :=
  (hy.viaMono hf).comm_of_injective (hy'.viaMono hf) hf h

lemma Comm.viaEpi {x' : Label X.Cut β} (h : x.Comm x') (hf : Function.Surjective f)
    (hx : x.Preserves f.ker) (hx' : x'.Preserves f.ker) :
    (x.viaEpi f hf).Comm (x'.viaEpi f hf) :=
  (hx.viaEpi hf).comm_of_surjective (hx'.viaEpi hf) hf h

variable {x' : Label X.Cut β}

lemma Comm.sub (h : x.Comm x') (hx : x.Preserves u) (hx' : x'.Preserves u) :
    (x.sub u).Comm (x'.sub u) :=
  hx.incl.comm_of_injective hx'.incl u.incl_injective h

lemma Comm.quot (h : x.Comm x') (hx : x.Preserves u) (hx' : x'.Preserves u) :
    (x.quot u).Comm (x'.quot u) :=
  hx.proj.comm_of_surjective hx'.proj u.proj_surjective h

lemma Comm.interval (h : x.Comm x')
    (hd : x.Preserves d) (hn : x.Preserves n)
    (hd' : x'.Preserves d) (hn' : x'.Preserves n) :
    (x.interval d n).Comm (x'.interval d n) :=
  (h.quot hd hd').sub (hd.quot_preserves hn) (hd'.quot_preserves hn')

variable {g : α → β}

lemma Preserves.map_sub' (h : x.Preserves u)
    (hg : AEMeasurable g x.mass) :
    (x.sub u).map g = (x.map g).sub u :=
  (h.sub.map' hg).unique (h.map' hg).sub

lemma Preserves.map_sub (h : x.Preserves u)
    (hg : Measurable g) :
    (x.sub u).map g = (x.map g).sub u :=
  h.map_sub' hg.aemeasurable

lemma Preserves.map_quot' (h : x.Preserves u)
    (hg : AEMeasurable g x.mass) :
    (x.quot u).map g = (x.map g).quot u :=
  (h.quot.map' hg).unique (h.map' hg).quot

lemma Preserves.map_quot (h : x.Preserves u)
    (hg : Measurable g) :
    (x.quot u).map g = (x.map g).quot u :=
  h.map_quot' hg.aemeasurable

lemma Preserves.map_viaMono' (h : y.Preserves f.range) (hf : Function.Injective f)
    (hg : AEMeasurable g y.mass) :
    (y.viaMono f hf).map g = (y.map g).viaMono f hf :=
  (((h.viaMono hf).push_mono hf).map' hg).eq_push'

lemma Preserves.map_viaMono (h : y.Preserves f.range) (hf : Function.Injective f)
    (hg : Measurable g) :
    (y.viaMono f hf).map g = (y.map g).viaMono f hf :=
  h.map_viaMono' hf hg.aemeasurable

lemma Preserves.map_viaEpi' (h : x.Preserves f.ker) (hf : Function.Surjective f)
    (hg : AEMeasurable g x.mass) :
    (x.viaEpi f hf).map g = (x.map g).viaEpi f hf :=
  (((h.viaEpi hf).push_epi hf).map' hg).eq_push'

lemma Preserves.map_viaEpi (h : x.Preserves f.ker) (hf : Function.Surjective f)
    (hg : Measurable g) :
    (x.viaEpi f hf).map g = (x.map g).viaEpi f hf :=
  h.map_viaEpi' hf hg.aemeasurable

lemma Preserves.map_interval' (hd : x.Preserves d) (hn : x.Preserves n)
    (hg : AEMeasurable g x.mass) :
    (x.interval d n).map g = (x.map g).interval d n :=
  ((hd.interval hn).map' hg).unique ((hd.map' hg).interval (hn.map' hg))

lemma Preserves.map_interval (hd : x.Preserves d) (hn : x.Preserves n) (hg : Measurable g) :
    (x.interval d n).map g = (x.map g).interval d n :=
  hd.map_interval' hn hg.aemeasurable

lemma intertwines_zero (x : Label X.Cut α) (y : Label Y.Cut α) :
    x.Intertwines 0 y :=
  fun s _ => Hom.map_le.mpr fun _ _ => (y.ev s).zero_mem

lemma Intertwines.add {g : X ⟶ₒ Y} (h : x.Intertwines f y) (k : x.Intertwines g y) :
    x.Intertwines (f + g) y :=
  fun s _ => Hom.map_le.mpr fun _ ha =>
    (y.ev s).add_mem (h.ev s (f.map_mem ha)) (k.ev s (g.map_mem ha))

lemma Intertwines.neg (h : x.Intertwines f y) : x.Intertwines (-f) y :=
  fun s _ => Hom.map_le.mpr fun _ ha => (y.ev s).neg_mem (h.ev s (f.map_mem ha))

def intertwiners (x : Label X.Cut α) (y : Label Y.Cut α) : AddSubgroup (X ⟶ₒ Y) where
  carrier := {f | x.Intertwines f y}
  zero_mem' := intertwines_zero x y
  add_mem' := Intertwines.add
  neg_mem' := Intertwines.neg

end Label
end OAI.NumberTheory.BSD
