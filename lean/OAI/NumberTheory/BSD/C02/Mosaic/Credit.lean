module

public import OAI.NumberTheory.BSD.C02.Mosaic.Kit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G
open HeckeWeil.AR Shape Filter

namespace Tiles
variable {F : Frame} {x y : Shape F} {T L : Tiles F} [T.Mixing] [L.Mixing]

theorem Map.shear (m : T.Map L)
    (hm : ∀ a (I : Slots) (g : I.GLQ) (u : T.row a I),
      (m.rowMap a).app I (Mixing.mix g u) = Mixing.mix g ((m.rowMap a).app I u))
    (f : Hom x y) (p : T.Pt (x.sum y)) :
    m.app (T.shear f p) = L.shear f (m.app p) := by
  apply L.enc_injective
  rw [L.enc_shear]
  refine T.shear_induction f p
    (fun g p q => L.enc (m.app q) = (L.enc (m.app p)).map (L.A.run g)) ?_ ?_
  · intro g h p q r hp hq
    rw [hq,hp, ← Submodule.map_comp]
    congr 1
    exact (LinearMap.ext fun t => (L.A.run_seq g h t).symm)
  · intro C g u
    rw [m.join,m.join,← L.enc_mix]
    exact congrArg _ (congrArg _ (funext fun i => hm _ _ _ _))


theorem shear_meet_move {e : Inc x y} (he : e.Onto) {u w hi : T.Pt x} {lo : T.Pt y}
    (hu : u ≤ hi) (hw : lo ≤ T.move he w) :
    T.shear e.hom (T.pair hi lo) ⊓ T.pair u (T.move he w) =
      T.shear e.hom (T.pair (u ⊓ w) lo) := by
  have iff (s) : T.A.run e.hom s ∈ T.enc (T.move he w) ↔ s ∈ T.enc w := by
    rw [T.mem_move, ← T.A.run_seq,Inc.hom_pr,T.A.run_id]
  apply T.enc_injective
  ext z
  rw [← T.A.pair_proj z]
  generalize T.A.fst z = s
  generalize T.A.snd z = t
  simp only [enc_inf,Submodule.mem_inf,mem_shear,enc_pair,Assign.pair_mem_prod]
  rw [← T.enc_le] at hu hw
  constructor
  · rintro ⟨⟨-,h⟩,p,q⟩
    have k := Submodule.sub_mem _ q (hw h)
    rw [sub_sub_cancel] at k
    exact ⟨⟨p,(iff s).mp k⟩,h⟩
  · rintro ⟨⟨p,q⟩,h⟩
    have k := Submodule.add_mem _ (hw h) ((iff s).mpr q)
    rw [sub_add_cancel] at k
    exact ⟨⟨hu p,h⟩,p,k⟩

end Tiles

namespace Kit
variable {V : Type} {ν : V → ℝ} (K : Kit ν)
  {x y : Shape K.F} {a b : Atom K.F} {I : Slots}
  {ι : Type} [Fintype ι] {r : ι → Shape K.F} {d : ∀ i, Inc (r i) x}
variable (v : V)

def credit (p : K.G.Pt x) (u : (K.L v).Pt x) := specCharge (K.spec v) p u

theorem cap (u : (K.L v).Pt x) : ∀ᶠ t in atTop, InCap (-t) t u :=
  (Scores.capped _ u).eventually

theorem eventually_credit (p : K.G.Pt x) (u : (K.L v).Pt x) :
    ∀ᶠ t in atTop, K.credit v p u =
      (-t) * len p + len (K.spec v p (t+t) ⊓ shift u t) := by
  filter_upwards [eventually_ge_atTop 0,K.cap v u] with t ht h
  rw [credit,(K.isSpec v).specCharge_eq _ ((neg_nonpos.mpr ht).trans ht) h,neg_neg,sub_neg_eq_add]

theorem credit_pair (p : K.G.Pt x) (q : K.G.Pt y)
    (u : (K.L v).Pt x) (w : (K.L v).Pt y) :
    K.credit v (K.G.pair p q) ((K.L v).pair u w) = K.credit v p u + K.credit v q w := by
  obtain ⟨t,h,h₁,h₂⟩ := ((K.eventually_credit v (K.G.pair p q) ((K.L v).pair u w)).and
    ((K.eventually_credit v p u).and (K.eventually_credit v q w))).exists
  rw [h,h₁,h₂,K.spec_pair, ← Scores.pair_shift, ← Tiles.pair_inf,Tiles.len_pair,Tiles.len_pair,
    mul_add,add_add_add_comm]

theorem credit_pack (hd : Cover d) (p : ∀ i, K.G.Pt (r i)) (u : ∀ i, (K.L v).Pt (r i)) :
    K.credit v (K.G.pack hd p) ((K.L v).pack hd u) = ∑ i, K.credit v (p i) (u i) := by
  obtain ⟨t,h,hi⟩ := ((K.eventually_credit v (K.G.pack hd p) ((K.L v).pack hd u)).and
    (eventually_all.mpr fun i => K.eventually_credit v (p i) (u i))).exists
  rw [h,K.spec_pack, ← Scores.pack_shift, ← Tiles.pack_inf,Tiles.len_pack,Tiles.len_pack,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => (hi i).symm)

theorem read_inCap (u : (K.L v).Pt (array I a)) {s t : ℝ} (h : InCap s t u) :
    InCap (s/K.Λ) (t/K.Λ) (K.read v u) := by
  constructor
  · rw [← K.read_anchor v,K.read_le]; exact h.1
  · rw [← K.read_anchor v,K.read_le]; exact h.2

theorem credit_plate (p : K.Icon I a) (u : (K.L v).Pt (array I a)) :
    K.credit v (K.plate p) u = K.unit (array I a) *
      charge (K.S.R v) (ind p) (K.read v u) := by
  obtain ⟨t,ht,h,_⟩ := (Scores.capped _ u).common (Scores.capped _ u)
  have hb := (neg_nonpos.mpr ht.le).trans ht.le
  rw [credit,(K.isSpec v).specCharge_eq _ hb h,len_plate,
    ← (K.S.arith.ordered v).specCharge_eq_charge p (K.read_cap v u),
    (K.isSpec0 v).specCharge_eq _ (div_le_div_of_nonneg_right hb K.pos.le) (K.read_inCap v u h),
    K.read_len,K.read_inf,K.read_spec,K.read_shift,sub_div,show -(-t)/K.Λ = -(-t/K.Λ) from neg_div ..,
    mul_add]
  congr 1
  rw [unit]
  field_simp [K.pos.ne']

theorem spec_graph (f : Hom x y) {t : ℝ} (ht : 0 ≤ t) :
    K.spec v (K.G.graph f ⊤) t = (K.L v).shear f ((K.L v).pair (anchor t) 0) := by
  have h (p : K.G.Pt (x.sum y)) : K.spec v (K.G.shear f p) t =
      (K.L v).shear f (K.spec v p t) :=
    (K.specMap v t).shear (fun _ _ => K.specMap_mix v t) f p
  rw [Tiles.graph,h,K.spec_pair,(K.isSpec v).top ht,(K.isSpec v).bot]

theorem shift_move {e : Inc x y} (he : e.Onto) (w : (K.L v).Pt x) (t : ℝ) :
    shift ((K.L v).move he w) t = (K.L v).move he (shift w t) :=
  (Scores.shiftMap _ t).move he w

theorem credit_move {e : Inc x y} (he : e.Onto) (u w : (K.L v).Pt x) :
    K.credit v (K.G.graph e.hom ⊤) ((K.L v).pair u ((K.L v).move he w)) = len (u ⊓ w) := by
  obtain ⟨t,h,ht,hu,hw⟩ :=
    ((K.eventually_credit v (K.G.graph e.hom ⊤) ((K.L v).pair u ((K.L v).move he w))).and
      ((eventually_ge_atTop 0).and ((K.cap v u).and (K.cap v ((K.L v).move he w))))).exists
  have lo : (0 : (K.L v).Pt y) ≤ (K.L v).move he (shift w t) := by
    rw [← shift_move]; simpa using (hw.shift t).1
  rw [h,Tiles.len_graph,Tiles.len_top,K.spec_graph v _ (add_nonneg ht ht),
    ← Scores.pair_shift,K.shift_move,Tiles.shear_meet_move he (hu.shift t).2 lo,
    Tiles.len_shear,Tiles.len_pair,← shift_inf,len_shift,len_zero]
  change _ + (len (u ⊓ w) + x.mass * t + 0) = _
  ring

theorem credit_diag (u w : (K.L v).Pt x) :
    K.credit v (K.G.graph (identity x) ⊤) ((K.L v).pair u w) = len (u ⊓ w) := by
  simpa using K.credit_move v (.id x) u w

end Kit
end OAI.NumberTheory.BSD.C02.Mosaic
