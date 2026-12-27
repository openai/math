module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Sums

/-!
# Extensions

An extension of mixed Hodge structures is good when all filtrations
are strict and intersection filtrations WF and WG also are strict.
Version for an exact triangle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

open Filter
open LinearMap (ker range)

theorem Regular.sep_iff (r : H.Regular) :
    H.Sep ↔ ∀ n p : ℤ, ∀ x ∈ H.W n ⊓ H.F p, ∀ y ∈ H.G (n+1-p),
      x-y ∈ H.W (n-1) → x ∈ H.W (n-1) := by
  refine ⟨fun s n p x hx y hy e => s n p ⟨⟨Submodule.mem_sup_right hx.2,
    Submodule.mem_sup.mpr ⟨_, e, _, hy, sub_add_cancel ..⟩⟩, hx.1⟩, ?_⟩
  rintro s n p x ⟨⟨hf,hg⟩,hw⟩
  obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨b, hb, y, hy, e⟩ := Submodule.mem_sup.mp hg
  have h : x ∈ H.W n :=
    ((H.W n).add_mem_iff_right (r.w_mono (by omega) ha)).mp hw
  refine (H.W _).add_mem ha (s n p x ⟨h,hx⟩ y hy ?_)
  rw [show x-y=b-a by rw [sub_eq_sub_iff_add_eq_add]; rw [e]; abel]
  exact (H.W _).sub_mem hb ha

variable {f : V →ₗ[ℂ] X}

private theorem bound_bot {F : Filter ℤ} [F.NeBot]
    {s : ℤ → Submodule ℂ V} {t : ℤ → Submodule ℂ X}
    (h : ∀ i x, x ∈ s i → f x ∈ t i)
    (hk : ∀ᶠ i in F, (s i).comap (ker f).subtype = ⊥)
    (ht : ∀ᶠ i in F, t i = ⊥) :
    ∃ i, s i = ⊥ := by
  obtain ⟨i, hk, ht⟩ := (hk.and ht).exists
  refine ⟨i, le_bot_iff.mp (fun x hx => ?_)⟩
  have e : x ∈ ker f := by simpa [ht] using h i x hx
  have e' : (⟨x,e⟩ : ker f) ∈ (s i).comap (ker f).subtype := hx
  rw [hk, Submodule.mem_bot] at e'
  simpa using congrArg Subtype.val e'

private theorem bound_top {F : Filter ℤ} [F.NeBot]
    {s : ℤ → Submodule ℂ V} {t : ℤ → Submodule ℂ X}
    (h : ∀ i, Lifts f (s i) (t i))
    (hk : ∀ᶠ i in F, (s i).comap (ker f).subtype = ⊤)
    (ht : ∀ᶠ i in F, t i = ⊤) :
    ∃ i, s i = ⊤ := by
  obtain ⟨i, hk, ht⟩ := (hk.and ht).exists
  refine ⟨i, top_le_iff.mp (fun x _ => ?_)⟩
  obtain ⟨y, hy, e⟩ := h i x (by simp [ht])
  have hy' : x - y ∈ ker f := by simp [e]
  have e' : (⟨_,hy'⟩ : ker f) ∈ (s i).comap (ker f).subtype := by simp [hk]
  exact ((s i).sub_mem_iff_left hy).mp e'

theorem Strict.bounded (h : H.Strict K f) (r : H.Regular)
    (ker' : (H.sub (ker f)).Bounded) (k : K.Bounded) : H.Bounded where
  toRegular := r
  w_bot := bound_bot (fun i _ hx => h.w i hx) ker'.eventually_w_bot k.eventually_w_bot
  w_top := bound_top h.lifts_w ker'.eventually_w_top k.eventually_w_top
  f_bot := bound_bot (fun i _ hx => h.f i hx) ker'.eventually_f_bot k.eventually_f_bot
  f_top := bound_top h.lifts_f ker'.eventually_f_top k.eventually_f_top
  g_bot := bound_bot (fun i _ hx => h.g i hx) ker'.eventually_g_bot k.eventually_g_bot
  g_top := bound_top h.lifts_g ker'.eventually_g_top k.eventually_g_top

theorem Strong.sep (h : H.Strong K f) (r : H.Regular)
    (ker' : (H.sub (ker f)).Sep) (r' : K.Regular) (k : K.Sep) : H.Sep := by
  rw [r.sep_iff]
  rintro n p x ⟨hx, hx'⟩ y hy l
  have l' : f x - f y ∈ K.W (n-1) := map_sub f x y ▸ h.w _ l
  have fx : f x ∈ K.W (n-1) :=
    r'.sep_iff.mp k n p _ ⟨h.w _ hx,h.f _ hx'⟩ _ (h.g _ hy) l'
  have fy : f y ∈ K.W (n-1) := by
    simpa using (K.W _).sub_mem fx l'
  obtain ⟨a, ⟨la,ha⟩, ea⟩ := h.lifts_wf _ _ x ⟨fx,h.f _ hx'⟩
  obtain ⟨b, ⟨lb,hb⟩, eb⟩ := h.lifts_wg _ _ y ⟨fy,h.g _ hy⟩
  let x' : ker f := ⟨x-a, by simp [ea]⟩
  let y' : ker f := ⟨y-b, by simp [eb]⟩
  have s := ((H.reflects_sub _).regular r).sep_iff.mp ker'
  refine ((H.W _).sub_mem_iff_left la).mp (s n p x'
    ⟨(H.W _).sub_mem hx (r.w_mono (by omega) la),(H.F _).sub_mem hx' ha⟩
    y' ((H.G _).sub_mem hy hb) ?_)
  change x-a-(y-b) ∈ H.W _
  rw [show x-a-(y-b)=x-y-(a-b) by abel]
  exact (H.W _).sub_mem l ((H.W _).sub_mem la lb)
theorem Strong.opp (h : H.Strong K f) (r : H.Regular) (surj : Surjective f)
    (ker' : (H.sub (ker f)).Opp) (k : K.Opp) : H.Opp := by
  intro n p x hx
  obtain ⟨y, hy, c, hc0, e⟩ := Submodule.mem_sup.mp (k n p (h.w _ hx))
  obtain ⟨a, ha0, b, hb0, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a, ha, rfl⟩ := (h.lifts_wf _ _ |>.of_surjective surj) ha0
  obtain ⟨b, hb, rfl⟩ := (h.lifts_wg _ _ |>.of_surjective surj) hb0
  obtain ⟨c, hc, rfl⟩ := (h.lifts_w _ |>.of_surjective surj) hc0
  let z : ker f := ⟨x-(a+b+c), by simp [e]⟩
  obtain ⟨y, hy, c', hc', e⟩ := Submodule.mem_sup.mp (ker' n p (x:=z) ((H.W _).sub_mem hx
    ((H.W _).add_mem ((H.W _).add_mem ha.1 hb.1) (r.w_mono (by omega) hc))))
  obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.mp hy
  have e' : a'.val + b'.val + c'.val = x-(a+b+c) := congrArg Subtype.val e
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr
    ⟨a+a'.val,Submodule.add_mem _ ha ha',b+b'.val,Submodule.add_mem _ hb hb',rfl⟩,
    c+c'.val,Submodule.add_mem _ hc hc',by rw [← (eq_sub_iff_add_eq.mp e')]; abel⟩

theorem Strong.extension (h : H.Strong K f) (r : H.Regular) (surj : Surjective f)
    (ker' : (H.sub (ker f)).Good) (k : K.Good) : H.Good where
  toBounded := h.bounded r ker'.toBounded k.toBounded
  opp := h.opp r surj ker'.opp k.opp
  sep := h.sep r ker'.sep k.toRegular k.sep

theorem Strict.rangeRestrict (h : H.Strict K f) :
    H.Strict (K.sub (range f)) f.rangeRestrict where
  toInto := (K.reflects_sub _).cancel h.toInto
  lifts_w i x hx := (h.lifts_w i x hx).imp fun _ ⟨ha,e⟩ => ⟨ha,Subtype.ext e⟩
  lifts_f i x hx := (h.lifts_f i x hx).imp fun _ ⟨ha,e⟩ => ⟨ha,Subtype.ext e⟩
  lifts_g i x hx := (h.lifts_g i x hx).imp fun _ ⟨ha,e⟩ => ⟨ha,Subtype.ext e⟩

theorem Strong.rangeRestrict (h : H.Strong K f) :
    H.Strong (K.sub (range f)) f.rangeRestrict where
  toStrict := h.toStrict.rangeRestrict
  lifts_wf i j x hx := (h.lifts_wf i j x hx).imp fun _ ⟨ha,e⟩ => ⟨ha,Subtype.ext e⟩
  lifts_wg i j x hx := (h.lifts_wg i j x hx).imp fun _ ⟨ha,e⟩ => ⟨ha,Subtype.ext e⟩

theorem Strict.good_range (h : H.Strict K f) (hH : H.Good)
    (stable : H.Stable (ker f)) : (K.sub (range f)).Good := by
  rw [← h.rangeRestrict.map_eq f.surjective_rangeRestrict]
  exact hH.map_of_stable _ f.surjective_rangeRestrict (by rwa [LinearMap.ker_rangeRestrict])

theorem Strong.good (h : H.Strong K f) (r : H.Regular)
    (hk : (H.sub (ker f)).Good) (hr : (K.sub (range f)).Good) : H.Good :=
  h.rangeRestrict.extension r f.surjective_rangeRestrict
    (by rwa [LinearMap.ker_rangeRestrict]) hr

theorem triangle {g : X →ₗ[ℂ] Y} {δ : Y →ₗ[ℂ] V}
    (hH : H.Good) (r : K.Regular) (hL : L.Good)
    (hf : H.Strict K f) (hg : K.Strong L g) (hδ : L.Filtered H δ)
    (hX : range f = ker g) (hY : range g = ker δ) (hV : range δ = ker f) :
    K.Good := by
  refine hg.good r ?_ ?_
  · rw [← hX]; exact hf.good_range hH (hV ▸ hδ.stable_range hL hH)
  · rw [hY]; exact hL.sub (hδ.stable_ker hL hH)

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
