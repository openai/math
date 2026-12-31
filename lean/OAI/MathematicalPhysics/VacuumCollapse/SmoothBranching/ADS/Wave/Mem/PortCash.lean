module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ChartAdd

/-!
# Closedness and amplitude bounds

Reflecting proof. Profile spaces are closed under limits.
Also joint liftability is closed with uniform pricing.

Some guarded liftability tools for packets and sheets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-! ## Liftability guarded by amplitude

Useful when an expression is liftable on the nonzero set of another,
and small when the latter is small.
-/

section
variable [Zoom]

variable {A R : Type} [Reps A R] {U : Set A}

/-- Valuation of amplitude of a family can be measured by a liftable scalar. -/
def Guard {V : Type} [Prices V] (g : A → V) (U : Set A) : Prop :=
  ∃ a : A → K, LiftsOn a U ∧ ∀ x ∈ U, ∀ q, Price q (a x) ↔ Price q (g x)

namespace Guard

private theorem through {f b : A → K}
    (hb : LiftsOn b U) (hle : ∀ x ∈ U, |f x| ≤ b x)
    (hf : LiftsOn f {x ∈ U | b x ≠ 0}) : LiftsOn f U := by
  let D := U ×ˢ (Set.univ : Set K)
  have hb' : LiftsOn (fun x => b x.1) D :=
    hb.comp (.fst .id) fun _ hm => hm.1
  have hf' : LiftsOn (fun x => f x.1) {x ∈ D | b x.1 ≠ 0} :=
    hf.comp (.fst .id) fun _ hm => ⟨hm.1.1, hm.2⟩
  have d : DetectOn D (fun x => b x.1 ≠ 0) := .neK hb' (.const 0)
  rw [liftsOn_iff_graph]
  constructor
  · refine (DetectOn.or (.lt (.snd .id) hb'.neg) (d.and_then (.lt (.snd .id) hf'))).congr ?_
    intro x hx
    rcases abs_le.mp (hle x.1 hx.1) with ⟨l,r⟩
    grind
  · refine (DetectOn.or (.lt hb' (.snd .id)) (d.and_then (.lt hf' (.snd .id)))).congr ?_
    intro x hx
    rcases abs_le.mp (hle x.1 hx.1) with ⟨l,r⟩
    grind

variable {V : Type} [Prices V] {g : A → V}

theorem comp {A' R' : Type} [Reps A' R'] {U' : Set A'} {l : A' → A}
    (hg : Guard g U) (hl : LiftsOn l U') (hm : Set.MapsTo l U' U) :
    Guard (fun x => g (l x)) U' :=
  let ⟨_,h,e⟩ := hg
  ⟨_, h.comp hl hm, fun _ hx => e _ (hm hx)⟩

variable {C T : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [AddCommGroup T] [Module ℝ T] [Reps C T] [RepsCart C T]

theorem lifts [AddCommGroup V] [PriceGroup V]
    (hg : Guard g U) {f : A → C} (d : ℝ)
    (hf : LiftsOn f {x ∈ U | g x ≠ 0})
    (hp : ∀ x ∈ U, ∀ q, Price q (g x) → Price (q - d) (f x)) :
    LiftsOn f U := by
  obtain ⟨a,h,e⟩ := hg
  refine LiftsOn.coord_iff.mpr fun i =>
    through (h.abs.mul (.const (mon (-d-1)))) ?_ ((hf.coord.apply i).mono ?_)
  · intro x hx
    by_cases hz : a x = 0
    · have he : f x = 0 := zero_of_price fun p => by
        rw [← add_sub_cancel_right p d]
        exact hp x hx _ ((e x hx _).mp (by simp [hz]))
      simp [he, hz]
    · obtain ⟨p,hp'⟩ := exists_exact hz
      have high : High (p+(-d-1)) (Cart.coord (f x) i) :=
        (Cart.price_coord.mpr (hp x hx p ((e x hx p).mp hp'.price)) i).high (by linarith)
      rw [← abs_of_nonneg (mul_nonneg (abs_nonneg (a x)) (mon_pos (-d-1)).le)]
      exact (high.abs_lt (hp'.abs.mul (.mon _)).low).le
  · rintro x ⟨hx,n⟩
    refine ⟨hx, fun z => n ?_⟩
    have he : a x = 0 := zero_of_price fun p => (e x hx p).mpr (by simp [z])
    simp [he]

theorem of_test [GenericAPI.SizeTheory] [GenericAPI.CompactTheory]
    {Y S : Type} [Reps Y S] {W : Set Y} (hW : CompactZ W) (hn : W.Nonempty)
    (f : A → Y → C)
    (hf : LiftsOn (Function.uncurry f) (U ×ˢ W))
    (hp : ∀ x ∈ U, ∀ q, Price q (g x) ↔ ∀ y ∈ W, Price q (f x y)) :
    Guard g U := by
  have : Nonempty Y := hn.to_subtype.map Subtype.val
  let m x y := Cart.size (f x y)
  have lm : LiftsOn (Function.uncurry m) (U ×ˢ W) := hf.post Cart.lifts_size
  have val : ∀ x y, 0 ≤ m x y ∧ ∀ q, Price q (m x y) ↔ Price q (f x y) :=
    fun x y => ⟨Cart.size_nonneg (f x y), fun _ => Cart.price_size⟩
  clear_value m
  choose! y hm hm' using fun x (hx : x ∈ U) =>
    hW.exists_isMaxOn hn (f := m x) (lm.comp (.pair (.const x) .id) fun _ hy => ⟨hx,hy⟩)
  refine ⟨fun x => m x (y x), ?_, fun x hx q => ?_⟩
  · refine lm.maxOn hW ?_
    exact fun x hx => ⟨⟨_,hm x hx,rfl⟩, by rintro _ ⟨_,h,rfl⟩; exact hm' x hx h⟩
  · rw [hp x hx]
    exact ⟨fun h _ hy => ((val _ _).2 _).mp (h.of_le (val _ _).1 (hm' x hx hy)),
      fun h => ((val _ _).2 _).mpr (h _ (hm x hx))⟩

end Guard

end

open Pack

section
variable [Zoom] [IntegrationTheory]

private theorem iCompact {a b : K} (h : a ≤ b) : CompactZ (Set.Icc a b) := by
  rw [← Set.uIcc_of_le h, ← boxZ_set_k]
  exact MeasureZ.compact_set _

variable [GenericAPI.CompactTheory]

private theorem bigCube (q : ℝ) (n : ℕ) :
    ∃ s : Set (Fin n → K), CompactZ s ∧ s.Nonempty ∧ ∀ x, Price q x → x ∈ s := by
  let k := mon (q-1)
  have h : 0 ≤ k := (mon_pos _).le
  refine ⟨{x | ∀ i, x i ∈ Set.Icc (-k) k}, .pi (fun _ => iCompact ((neg_nonpos.mpr h).trans h)),
    ⟨0, fun _ => ⟨neg_nonpos.mpr h,h⟩⟩, fun x hx i => ?_⟩
  exact abs_le.mp ((show High (q-1) (x i) from (hx i).high (by linarith)).abs_lt_mon.le)

variable [GenericAPI.SizeTheory] {A R : Type} [Reps A R] {U : Set A}

theorem Guard.rad {g : A → Rad}
    (hg : LiftsOn (Function.uncurry g) (U ×ˢ Set.univ))
    (q : ℝ) (hs : ∀ a ∈ U, ∀ x, g a x ≠ 0 → Price q x) : Guard g U := by
  obtain ⟨W,hW,nW,bW⟩ := bigCube q 4
  refine Guard.of_test hW nW g (hg.mono (fun _ h => ⟨h.1,trivial⟩))
    (fun a ha t => ⟨fun h x _ => h x, fun h x => ?_⟩)
  by_cases hz : g a x = 0
  · simp [hz]
  exact h x (bW x (hs a ha x hz))

theorem Guard.sheets {g : A → Sheets}
    (hg : ∀ j, LiftsOn (fun t : A × K × Y => g t.1 j t.2.1 t.2.2) (U ×ˢ Set.univ))
    (s : ℝ) (hs : ∀ a ∈ U, ∀ j, ∃ p q, Web p q s (g a j)) : Guard g U := by
  obtain ⟨W,hW,nW,bW⟩ := bigCube (-s) 2
  have h : 0 < 2*K.pi := mul_pos (by norm_num) K.pi_pos
  refine Guard.of_test ((iCompact h.le).prod hW)
    ((Set.nonempty_Icc.mpr h.le).prod nW) (fun a t j => g a j t.1 t.2)
    (.pi (fun j => (hg j).mono (fun _ m => ⟨m.1,trivial⟩)))
    (fun a ha t => ⟨fun hp _ _ j => hp j _ _, fun hp j ψ y => ?_⟩)
  obtain ⟨p,q,hw⟩ := hs a ha j
  by_cases z : g a j ψ y = 0
  · simp [z]
  obtain ⟨k,ki,l,r⟩ := IntK.exists_floor (ψ / (2*K.pi))
  rw [le_div_iff₀ h] at l
  rw [div_lt_iff₀ h] at r
  rw [← hw.periodic.sub_period ψ ki]
  exact hp (_, y) ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, bW y (hw.support _ _ z)⟩ j

end

private theorem pair_cost {A B : Type} [Prices A] [Prices B] {a : A} {b : B}
    (ha : ∃ t, Price t a) (hb : ∃ t, Price t b) : ∃ t, Price t (a,b) :=
  let ⟨p,h⟩ := ha
  let ⟨q,k⟩ := hb
  ⟨min p q, h.mono (min_le_left ..), k.mono (min_le_right ..)⟩

private theorem pi_cost {A ι : Type} [Prices A] [Finite ι] {a : ι → A}
    (h : ∀ i, ∃ t, Price t (a i)) : ∃ t, Price t a := by
  choose t ht using h
  obtain ⟨b,hb⟩ := (Set.finite_range t).bddBelow
  exact ⟨b, fun i => (ht i).mono (hb ⟨i,rfl⟩)⟩

variable [Request] [Design] [Block] [Loom]

section
variable [IntegrationTheory] [GenericAPI.CompactTheory]

private theorem label_net :
    ∃ s : Set Word, CompactZ s ∧ (∀ w, Short w → w ∈ s) ∧ ∀ w ∈ s, IntWord w :=
  ⟨{w | ∀ i, w i ∈ (gridBoxZ (-Loom.L) Loom.L).set},
   .pi (fun _ => MeasureZ.compact_set _),
   fun _ h i => mem_gridBoxZ_set_k.mpr ⟨h.int i, abs_le.mp (h.lt i).le⟩,
   fun _ h i => (mem_gridBoxZ_set_k.mp (h i)).1⟩

variable [GenericAPI.SizeTheory]

private theorem harm_cost {v : Venue} {x : Vars} (h : v.Shape x) : ∃ t, Price t x.harm := by
  obtain ⟨s,c,a,b⟩ := label_net
  have g : Guard x.harm s := by
    refine .sheets (fun j => (h.lifts j).mono (fun _ m => b _ m.1))
      (max (v.p-v.r) (max v.p v.sat-v.sat)) (fun w _ j =>
        ⟨_, _, ((h.harm w).web j).mono le_rfl le_rfl ?_⟩)
    unfold Venue.pw Venue.ew
    split
    · exact le_max_left ..
    · exact le_max_right ..
  obtain ⟨f,l,e⟩ := g
  obtain ⟨t,ht⟩ := c.exists_price_image l
  refine ⟨t, fun w => ?_⟩
  by_cases hz : x.harm w = 0
  · simp [hz]
  have m := a w (h.shot hz).2.2.1.1.1
  exact (e w m t).mp (ht w m)

theorem Venue.Shape.price_finite [RibbonTheory] {v : Venue} {x : Vars}
    (h : v.Shape x) : ∃ t, Price t x :=
  show ∃ t, Price t (x.m,x.f,x.u,x.nu,x.b,x.geo,x.harm) from
  pair_cost (pi_cost fun i => pi_cost fun j => ((h.m i).ribbon j).exists_price) <|
  pair_cost (pi_cost fun i => pi_cost fun j => ((h.f i).ribbon j).exists_price) <|
  pair_cost (pi_cost fun i => pi_cost fun j => ((h.u i).web j).exists_web_price) <|
  pair_cost (exists_price _) <| pair_cost (exists_price _) <| pair_cost (exists_price _) (harm_cost h)

end

/-! ## Limits -/

section
variable [RibbonTheory]

omit [Loom] in
theorem Chirps.Reg.of_near {p} {x : Chirps}
    (h : ∀ t, ∃ y, Chirps.Reg p y ∧ Price t (y - x)) : Chirps.Reg p x where
  ribbon j := RibbonTheory.ribbon_of_approx fun t =>
    let ⟨_,a,b⟩ := h t
    ⟨_, a.ribbon j, b j⟩
  flip j ψ := eq_of_price fun t => by
    obtain ⟨y,a,b⟩ := h t
    have l : Price t (y j.rev (ψ+K.pi) - _) := b j.rev (ψ+K.pi)
    apply l.sub_symm.sub_trans
    rw [a.flip]
    exact b j ψ

omit [Loom] in
theorem Sheets.Reg.of_near {p e s} {x : Sheets}
    (h : ∀ t, ∃ y, Sheets.Reg p e s y ∧ Price t (y - x)) : Sheets.Reg p e s x where
  web j := RibbonTheory.web_of_approx fun t =>
    let ⟨_,a,b⟩ := h t
    ⟨_, a.web j, b j⟩
  flip j ψ z := eq_of_price fun t => by
    obtain ⟨q,hq⟩ := exists_price s
    obtain ⟨y,a,b⟩ := h (max t (t-q))
    have l : Price t (y j.rev (ψ+K.pi) (yflip z) - _) :=
      (b j.rev _ _).mono (le_max_left ..)
    apply l.sub_symm.sub_trans
    rw [a.flip, ← smul_sub]
    exact (hq.smul (b j ψ z)).mono (by linarith [le_max_right t (t-q)])

theorem Venue.Shape.of_near {v : Venue} {x : Vars}
    (h : ∀ t, ∃ y, v.Shape y ∧ Price t (y - x)) : v.Shape x := by
  choose y a b using h
  constructor
  · exact fun i => .of_near fun t => ⟨_, (a t).m i, (b t).1 i⟩
  · exact fun i => .of_near fun t => ⟨_, (a t).f i, (b t).2.1 i⟩
  · exact fun i => .of_near fun t => ⟨_, (a t).u i, (b t).2.2.1 i⟩
  · intro i n
    exact ⟨(eq_of_price fun t => by rw [← ((a t).off n).1]; exact (b t).1 i).symm,
      (eq_of_price fun t => by rw [← ((a t).off n).2.1]; exact (b t).2.1 i).symm,
      (eq_of_price fun t => by rw [← ((a t).off n).2.2.1]; exact (b t).2.2.1 i).symm,
      (eq_of_price fun t => by rw [← ((a t).off n).2.2.2]; exact (b t).2.2.2.1 i).symm⟩
  · exact fun {i} n =>
      (eq_of_price fun t => by rw [← (a t).geo n]; exact (b t).2.2.2.2.2.1 i).symm
  · intro w n
    by_contra e
    apply n
    symm
    refine eq_of_price fun t => ?_
    have hz := not_not.mp (mt ((a t).shot (w := w)) e)
    rw [← hz]
    exact (b t).2.2.2.2.2.2 w
  · exact fun w => .of_near fun t => ⟨_, (a t).harm w, (b t).2.2.2.2.2.2 w⟩
  · exact fun j => .limit fun t =>
      ⟨_, (a t).lifts j, fun _ _ => (b t).2.2.2.2.2.2 _ j _ _⟩

variable [IntegrationTheory] [GenericTheory]

theorem Venue.Fit.of_near {v : Venue} {x : Vars}
    (h : ∀ t, ∃ y, v.Fit y ∧ Price t (y - x)) : v.Fit x := by
  choose y a b using h
  have hx : v.Shape x := .of_near fun t => ⟨_, (a t).toShape, b t⟩
  refine ⟨hx, fun i j => ?_⟩
  symm
  refine eq_of_price fun t => ?_
  rw [← (a t).mean i j, ← integralZ_sub]
  exact price_circleZ
    (((((a t).f i).ribbon j).lifts.sub ((hx.f i).ribbon j).lifts).restrict _)
    (fun ψ _ => (b t).2.1 i j ψ)

theorem Venue.port_room (v : Venue) : v.Room where
  mono h := h.mono
  finite h := h.toShape.price_finite
  cash := {
    zero := ⟨.zero, .zero⟩
    add h g := ⟨h.1.add g.1, h.2.add g.2⟩
    smul h g := ⟨g.1.smul _, h.smul g.2⟩
    mono h g := ⟨h.1,h.2.mono g⟩
    close {p} _ h := ⟨(h (p-1) (by linarith)).1, .close fun q l => (h q l).2⟩
    bound h := h.2
    limit hs h := by
      refine ⟨.of_near (fun p => ?_), (Wallet.cash Vars).law.limit hs (h.mono fun _ m => m.2)⟩
      obtain ⟨n,a,b⟩ := (h.and (hs p)).exists
      exact ⟨_,a.1,b⟩
  }

end

theorem Vars.Joint.port_limit {P R : Type} [Reps P R] {U : Set P} {a : P → Vars}
    (h : ∀ q, ∃ b, Vars.Joint b U ∧ (∀ y ∈ U, Price q (a y - b y))) :
    Vars.Joint a U := by
  choose b l e using h
  have e' (q y) (hy : y ∈ U) := (e q y hy).sub_symm
  exact {
    m i j := .limit fun q => ⟨_, (l q).m i j, fun _ m => (e' q _ m).1 i j _⟩
    f i j := .limit fun q => ⟨_, (l q).f i j, fun _ m => (e' q _ m).2.1 i j _⟩
    u i j := .limit fun q => ⟨_, (l q).u i j, fun _ m => (e' q _ m).2.2.1 i j _ _⟩
    nu := .limit fun q => ⟨_, (l q).nu, fun _ m => (e' q _ m).2.2.2.1⟩
    b := .limit fun q => ⟨_, (l q).b, fun _ m => (e' q _ m).2.2.2.2.1⟩
    geo := .limit fun q => ⟨_, (l q).geo, fun _ m => (e' q _ m).2.2.2.2.2.1⟩
    harm j := .limit fun q =>
      ⟨_, (l q).harm j, fun _ m => (e' q _ m.1).2.2.2.2.2.2 _ j _ _⟩
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
