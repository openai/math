module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Peak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]

/-!
# Finite systems at edge scales

Normalize all cap offsets by δ²c, the scale on which mark increments
are finite. We will track an objective gap on finite systems, to
which we may charge costs incurred by upgrades. Some system
extensions carry a shift that cancels exactly between baseline and
objective.
-/

abbrev Tap (M : Arena Op) (d : Type) := M.A × Tag d
abbrev Book (M : Arena Op) (d : Type) := System M (Tag d)
abbrev Tape (M : Arena Op) (d : Type) := Set (Tap M d)

structure Market (Op : Type v) [Ring Op] [Algebra ℚ Op] (d : Type) [Fintype d] where
  B : Basis d
  a : ℝ
  pos : 0 < a
  ready : Ready d Op

variable {M : Arena Op}
variable {J : Type} [Fintype J]

namespace Scale

variable (s : Scale d)

abbrev Leg := Option ↥s.sites

def leg (t : Tag d) : s.Leg :=
  if h : t.site ∈ s.sites then some ⟨t.site,h⟩ else none

def pos : Option s.Leg → Point d
  | none => 0
  | some none => e
  | some (some i) => i.val s.δ

end Scale

namespace Market

variable (D : Market Op d)

def setup (s : Scale d) : Setup Op d (Tag d) where
  K := s.Leg
  leg := s.leg
  bonus t := t.bonus s.δ
  T := s.T
  T_pos := s.tpos
  a := D.a
  a_pos := D.pos
  pos := s.pos
  origin := rfl
  E := D.ready.engine s.pos

theorem same_leg (s : Scale d) {t t' : Tag d} (h : t.site = t'.site) :
    (D.setup s).leg t = (D.setup s).leg t' := by simp [setup, Scale.leg, h]

theorem pos_base (s : Scale d) (h : ℝ) :
    (D.setup s).pos (some ((D.setup s).leg (base h))) = e := by
  simp only [setup, Scale.leg,base_site]
  split <;> rfl

theorem quote (P : Page d) (W : Chart d J) :
    ∀ᶠ s in fine, (D.setup s).Quote (Item.tag P) W (rate D.B D.a s.T s.δ W) := by
  have hp : ∀ᶠ s in fine, ∀ i ∈ W,
      (Item.tag P i.2).site ∈ s.sites ∧ i.2.bonus s.δ < D.a :=
    (eventually_all_finset W).mpr fun i _ =>
      by
        have h := (fine_δ (d := d)).eventually (Item.bonus_lt D.pos i.2)
        exact (fine_site _).and h
  filter_upwards [hp] with s hs z
  have hbonus : (D.setup s).bonus ∘ Item.tag P = fun i => i.bonus s.δ := by
    ext i; simp [setup]
  unfold Setup.model
  rw [hbonus]
  refine D.B.formula _ (D.setup s).E.geom P _ _ s.tpos W _ _ rfl
    (fun i => i.pos s.δ) _ ?_ (fun i hi => (hs i hi).2) _
  intro i hi
  simp only [setup, Function.comp_apply, Scale.leg, _root_.dite_eq_left (hs i hi).1, Scale.pos]
  exact Item.tag_site _ _ s.dpos.le

def Cap (s : Scale d) (S : Book M d) (p : ℝ) : Prop :=
  (D.setup s).Cap S (p * factor s)

/-- Increment from S to T is at most z (in limsup). -/
def Cost (S T : Book M d) (z : ℝ) : Prop :=
  ∀ r > z, ∀ᶠ s in fine, ∀ p : ℝ, D.Cap s S p → D.Cap s T (p+r)

/-- Exact shift at scale. -/
def Shift (S S' : Book M d) (m : Scale d → ℝ) : Prop :=
  ∀ᶠ s in fine, ∀ p : ℝ, D.Cap s S p ↔ D.Cap s S' (p + m s)

def Gap (S O : Book M d) (g : ℝ) : Prop :=
  ∀ z, D.Cost S (S ∪ O) z → g ≤ z

variable {D} {S T U O : Book M d} {s : Scale d} {p q z z' g : ℝ}

theorem Cap.mono (h : D.Cap s S p) (hp : p ≤ q) : D.Cap s S q :=
  Game.Cap.mono h (mul_le_mul_of_nonneg_right hp (factor_pos D.B _).le)

theorem Cap.subset (h : D.Cap s S p) (ht : T ⊆ S) : D.Cap s T p :=
  Setup.cap_sub ht h

theorem Cap.nonneg (h : D.Cap s S p) : 0 ≤ p :=
  nonneg_of_mul_nonneg_left (Game.Cap.nonneg h ((D.setup s).seed S)) (factor_pos D.B _)

theorem Cost.mono (h : D.Cost S T z) (hz : z ≤ z') : D.Cost S T z' :=
  fun r hr => h r (hz.trans_lt hr)

theorem Cost.subset (h : D.Cost S T z) (hu : U ⊆ T) : D.Cost S U z :=
  fun r hr => (h r hr).mono fun _ hs p hp => (hs p hp).subset hu

theorem cost_zero (h : ∀ᶠ s in fine, ∀ p : ℝ, D.Cap s S p → D.Cap s T p) :
    D.Cost S T 0 :=
  fun _ hr => h.mono fun _ hs p hp => (hs p hp).mono (le_add_of_nonneg_right hr.le)

theorem cost_subset (h : T ⊆ S) : D.Cost S T 0 :=
  cost_zero (Eventually.of_forall fun _ _ hp => hp.subset h)

theorem Cost.trans (h : D.Cost S T z) (h' : D.Cost T U z') : D.Cost S U (z+z') := by
  intro r hr
  obtain ⟨r₁,h1,h2⟩ := exists_between (lt_sub_iff_add_lt.mpr hr)
  filter_upwards [h r₁ h1, h' (r-r₁) (by linarith)] with s hs hs' p hp
  simpa only [add_assoc, add_sub_cancel] using hs' _ (hs p hp)

theorem cost_insert {f : M.A} {t : Tag d}
    (h : ∀ᶠ s in fine, (D.setup s).Span S ((D.setup s).leg t) f ((D.setup s).bonus t)) :
    D.Cost S (insert (f,t) S) 0 :=
  cost_zero (h.mono fun _ hs _ hp => Setup.cap_insert hp hs)

theorem Gap.mono (h : D.Gap S O g) (hz : z ≤ g) : D.Gap S O z :=
  fun r hr => hz.trans (h r hr)

theorem Gap.pay (h : D.Gap S O g) (hc : D.Cost S T z) (ht : S ⊆ T) :
    D.Gap T O (g-z) := by
  intro r hr
  rw [sub_le_iff_le_add']
  exact h _ ((hc.trans hr).subset (Finset.union_subset_union ht Finset.Subset.rfl))

theorem gap_empty (D : Market Op d) : D.Gap (∅ : Book M d) ∅ 0 := by
  intro z hz
  by_contra! h
  obtain ⟨r,hr,h0⟩ := exists_between h
  apply h0.not_ge
  obtain ⟨s,h⟩ := (hz r hr).exists
  have he : D.Cap s (∅ : Book M d) 0 := by
    rw [Cap, zero_mul]
    exact Setup.cap_empty _
  simpa using (h 0 he).nonneg

theorem Gap.over (h : D.Gap S O g) (ho : O ⊆ S) : g ≤ 0 :=
  h 0 (cost_subset (Finset.union_subset Finset.Subset.rfl ho))

variable {m m' : Scale d → ℝ} {S' T' : Book M d}

theorem Cost.cancel_sub (h : D.Cost S' T' z) (h1 : D.Shift S S' m) (h2 : D.Shift T T' m')
    (hl : Tendsto (fun s => m' s - m s) fine (𝓝 g)) : D.Cost S T (z-g) := by
  intro r hr
  obtain ⟨q,hq,hq'⟩ := exists_between (sub_lt_iff_lt_add.mp hr)
  have he := hl.eventually (lt_mem_nhds (show q-r < g by linarith))
  unfold Shift at h1 h2
  filter_upwards [h q hq,h1,h2,he] with s hs hs1 hs2 he p hp
  rw [hs2]
  exact (hs _ ((hs1 p).mp hp)).mono (by linarith only [he])

theorem Gap.increase {O' : Book M d} (h : D.Gap S O g) (h1 : D.Shift S S' m)
    (h2 : D.Shift (S ∪ O) (S' ∪ O') m')
    (hl : Tendsto (fun s => m' s - m s) fine (𝓝 z)) : D.Gap S' O' (g+z) :=
  fun _ hc => le_sub_iff_add_le.mp (h _ (hc.cancel_sub h1 h2 hl))

theorem Gap.push {N : Arena Op} (h : D.Gap S O g) (L : Lift M N) :
    D.Gap (S.image L.taps) (O.image L.taps) g := by
  intro z hz
  rw [← Finset.image_union] at hz
  refine h _ fun r hr => ?_
  filter_upwards [hz r hr] with s hs p hp
  exact (Setup.cap_image L).mp (hs _ ((Setup.cap_image L).mpr hp))

variable {P : Page d} {f : M.A}

/-- Local right expansions valid at all fine scales. -/
def Local (D : Market Op d) (S : Book M d) (f : M.A) (t : Tag d) : Prop :=
  ∀ᶠ s in fine, (D.setup s).Span S ((D.setup s).leg t) f ((D.setup s).bonus t)

variable {t t' t'' : Tag d} {f' : M.A}

theorem Local.cost (h : D.Local S f t) : D.Cost S (insert (f,t) S) 0 := cost_insert h

theorem local_tap (h : (f,t) ∈ S) : D.Local S f t :=
  Eventually.of_forall fun _ => Setup.tap h

theorem local_zero : D.Local S 0 t := Eventually.of_forall fun _ => Setup.Span.zero

theorem Local.add (h : D.Local S f t) (h' : D.Local S f' t) :
    D.Local S (f+f') t :=
  (Eventually.and h h').mono fun _ hx => hx.1.add hx.2

theorem Local.sub (h : D.Local S f t) (h' : D.Local S f' t) :
    D.Local S (f-f') t :=
  (Eventually.and h h').mono fun _ hx => hx.1.sub hx.2

theorem Local.smul (h : D.Local S f t) (c : ℚ) : D.Local S (c • f) t :=
  Eventually.mono h fun _ hx => hx.smul c

theorem Local.lower (h : D.Local S f t) (hs : t.site = t'.site)
    (hb : ∀ δ : ℝ, 0 < δ → t'.bonus δ ≤ t.bonus δ) : D.Local S f t' :=
  Eventually.mono h fun s hx => (D.same_leg s hs) ▸ (hx.lower (hb _ s.dpos))

theorem Local.mul (h : D.Local S f t) (h' : D.Local S f' t')
    (hs : t.site = t''.site) (hs' : t'.site = t''.site)
    (hb : ∀ δ : ℝ, t''.bonus δ = t.bonus δ + t'.bonus δ) : D.Local S (f*f') t'' :=
  (Eventually.and h h').mono fun s ⟨hx,hy⟩ => by
    rw [D.same_leg s hs] at hx
    rw [D.same_leg s hs'] at hy
    exact (hx.mul hy).lower (hb s.δ).le

variable {a b c r : ℝ} {C : Cut d} {u : Dir d}

theorem Local.lower_facet (h : D.Local S f (facet P ⟨u,c⟩)) (hc : c ≤ r) :
    D.Local S f (facet P ⟨u,r⟩) := by
  refine h.lower rfl fun δ hδ => ?_
  change -(δ*r) ≤ -(δ*c)
  gcongr

theorem Local.lower_base (h : D.Local S f (base a)) (ha : b ≤ a) :
    D.Local S f (base b) :=
  h.lower rfl fun δ _ => mul_le_mul_of_nonneg_left ha (sq_nonneg δ)

theorem power {n : ℕ} (hn : 0 < n) {w : ℝ}
    (hf : (f,mark ⟨w,a⟩) ∈ S) (hg : (f^n,mark ⟨w,n*b⟩) ∈ S)
    (hab : a ≤ b) : D.Cost S (insert (f, mark ⟨w,b⟩) S) 0 := by
  intro z hz
  have ht := tendsto_const_nhds.div_atTop (a := (b-a)*(n-1)) (fine_T (d := d))
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hz D.B.pos))] with s hs p hp
  refine Game.Cap.mono (Setup.cap_power hp n hn (Setup.tap (t := mark ⟨w,a⟩) hf)
    (mul_le_mul_of_nonneg_left hab (sq_nonneg _)) ?_) ?_
  · apply (Setup.tap (C := D.setup s) hg).lower
    change s.δ^2 * b * n ≤ s.δ^2 * (n*b)
    exact le_of_eq (by ring)
  · rw [add_mul]
    gcongr
    change (s.δ^2*b - s.δ^2*a)*(n-1) / s.T ≤ z * (s.δ^2*factorC d)
    rw [← mul_sub, mul_assoc, mul_div_assoc, mul_left_comm z]
    exact mul_le_mul_of_nonneg_left hs.le (sq_nonneg _)

/-- Right operator expansion at base tag. -/
theorem local_operator {I : Type*} {s : Finset I} {g : I → M.A} {coeff : I → Op}
    (he : M.ι f = ∑ i ∈ s, M.ι (g i) * .single 0 (coeff i))
    (hg : ∀ i ∈ s, (g i,base a) ∈ S) : D.Local S f (base a) := by
  apply Eventually.of_forall
  intro t
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨slot (Fin n), fun j => ⟨_,_,.atom (hg _ (e.symm j).property) rfl⟩,
    fun j => coeff (e.symm j), fun _ => le_rfl, fun _ => Or.inl (D.pos_base ..), ?_⟩
  rw [he]
  exact (s.sum_attach (fun i => M.ι (g i) * .single 0 (coeff i))).symm.trans
    (e.symm.sum_comp _).symm

theorem local_one_base : D.Local S 1 (base 0) :=
  Eventually.of_forall fun s => Setup.Can.one.span.lower (by change s.δ^2 * 0 ≤ 0; simp)

theorem new_shift (D : Market Op d) (P : Page d) (W : Chart d J)
    {y : J → M.Row} (hy : Function.Injective y) (hx : ∀ j, Fresh (y j) S) :
    D.Shift S (S ∪ run (Item.tag P) (M.X ∘ y) W) (fun s => bill D.B D.a s W) := by
  unfold Shift
  filter_upwards [D.quote P W] with s hs p
  rw [Cap,Cap, bill,add_mul,div_mul_cancel₀ _ (factor_pos D.B _).ne']
  exact hs.step hy hx

/-- Cost comparison for any one-page chart. -/
theorem cost_due {W : Chart d J} {v : Vec J} {h : ℝ} (hb : Peak.Base W v h)
    (P : Page d) (L : Form) {F : J → M.A} (hF : ∀ j, M.aug (F j) = 0)
    (ht : ∀ i ∈ W, D.Local S (lc F i.1) (Item.tag P i.2)) :
    D.Cost S (insert (lc F v, mark L) S) (due D.a W v L) := by
  let V := insert (v,.mark L) W
  unfold Local at ht
  intro r hr
  have he := (bill_limit D.B D.pos hb L).eventually (gt_mem_nhds hr)
  filter_upwards [he, (eventually_all_finset W).mpr ht,D.quote P W,D.quote P V]
    with s he ht h1 h2 p hp
  have h3 := Setup.cap_increment hp h1 h2 (Finset.subset_insert ..) hF ht
  have h4 : insert (lc F v, mark L) S ⊆ S ∪ run (Item.tag P) F V :=
    Finset.insert_subset
      (Finset.mem_union_right _ (in_run (Finset.mem_insert_self ..)))
      Finset.subset_union_left
  refine Game.Cap.mono (Setup.cap_sub h4 h3) ?_
  rw [add_mul]
  gcongr
  rw [bill,bill,←sub_div] at he
  exact (div_le_iff₀ (factor_pos D.B _)).mp he.le

end Market

/-! ## Chart entries on one form -/

def pack (R : Cell d) (h : ℝ) (L : Form) : Finset (Item d) :=
  insert (.mark L) (insert (.mark ⟨0,h⟩) (R.image Item.facet))

def line (v : Vec J) (W : Finset (Item d)) : Chart d J :=
  W.image (Prod.mk v)

def put (f : M.A) (P : Page d) (W : Finset (Item d)) : Book M d :=
  W.image fun i => (f,Item.tag P i)

variable {P : Page d} {f : M.A} {W : Finset (Item d)} {R : Cell d} {h a : ℝ} {L L' : Form}

omit [Fintype d] in section

lemma mark_pack : .mark L ∈ pack R h L := by simp [pack]
lemma base_pack : .mark ⟨0,h⟩ ∈ pack R h L := by simp [pack]
lemma facet_pack {C} (hc : C ∈ R) : .facet C ∈ pack R h L := by simp [pack,hc]

lemma in_put {i} (hi : i ∈ W) : (f,Item.tag P i) ∈ put f P W :=
  Finset.mem_image_of_mem _ hi

lemma run_line (F : J → M.A) (v : Vec J) :
    run (Item.tag P) F (line v W) = put (lc F v) P W := by
  rw [run,line,Finset.image_image]
  rfl

lemma lc_unit (F : Unit → M.A) : lc F 1 = F () := by simp [lc]

lemma run_insert (F : J → M.A) (v : Vec J) (L : Form) (s : Chart d J) :
    run (Item.tag P) F (insert (v,.mark L) s) =
      insert (lc F v,mark L) (run (Item.tag P) F s) :=
  Finset.image_insert ..

lemma fresh_put {x} (hf : M.Fresh x f) : Fresh x (put f P W) := by
  intro _ ht
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ht
  exact hf

lemma base_line (v : Vec J) : Peak.Base (line v (pack R h L)) v h :=
  Peak.base (Finset.mem_image_of_mem _ base_pack)

end

namespace Peak

section

variable (v : Vec J) (W) (x : Plane d) (l : ℝ)

/-- This form contributes no active entry. -/
def Quiet := ∀ i ∈ W, ¬ Active 0 x l i

lemma span_line (S : Submodule ℚ (Vec J)) :
    span 0 (line v W) x l ≤ S ↔ Quiet W x l ∨ v ∈ S := by
  rw [span_le]
  simp only [line,Finset.forall_mem_image]
  by_cases h : v ∈ S <;> simp [h,Quiet]

lemma quiet_line (h : v ∉ span 0 (line v W) x l) : Quiet W x l :=
  ((span_line ..).mp le_rfl).resolve_right h

lemma quiet_iff (ha : a < x.1) :
    Quiet (pack R h L) x l ↔ x ∈ region a R ∧ max (L.level x) h ≤ l := by
  simp [pack,Quiet,Active,mem_region,ha]
  tauto

end

lemma hit_line {v : Vec J} (hv : v ≠ 0) (x : Plane d) (l : ℝ) :
    Hit a 0 (line v W) v L x l ↔
      a < x.1 ∧ l < L.level x ∧ Quiet W x l := by
  simp only [Hit,sq,zero_mul,add_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨quiet_line _ _ _ _, fun h hv' => hv ?_⟩
  exact ((span_line _ _ _ _ ⊥).mpr (.inl h)) hv'

lemma fee_pack (a : ℝ) (R : Cell d) (h : ℝ) (L L' : Form) (x : Plane d) :
    fee a 0 (line (1 : Vec Unit) (pack R h L)) 1 L' x =
      (region a R).indicator
        (fun z => max (L'.level z - max (L.level z) h) 0) x := by
  have hi (l : ℝ) : Hit a 0 (line (1 : Vec Unit) (pack R h L)) 1 L' x l ↔
      x ∈ region a R ∧ l ∈ Set.Ico (max (L.level x) h) (L'.level x) := by
    rw [hit_line one_ne_zero, Set.mem_Ico]
    by_cases ha : a < x.1
    · rw [quiet_iff _ _ ha]
      tauto
    · simp [ha,mem_region]
  by_cases hx : x ∈ region a R
  · rw [Set.indicator_of_mem hx,←strip_integral]
    exact integral_congr_ae (ae_of_all _ fun _ => by simp [delta,hi,hx,strip,Set.indicator_apply])
  · simp [fee,delta,hi,hx]

end Peak
lemma due_price (L' : Form) (hl : ∀ x ∈ region a R, h ≤ L.level x) :
    due a (line (1 : Vec Unit) (pack R h L)) 1 L' = price a R L L' := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [Peak.fee_pack, gain]
  by_cases hx : x ∈ region a R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,max_eq_left (hl x hx)]
  · simp [hx]

namespace Market

variable {D : Market Op d} {S O : Book M d} {g z : ℝ}

theorem cost_put (hf : M.aug f = 0)
    (hb : D.Local S f (base h)) (hm : D.Local S f (mark L))
    (ht : ∀ C ∈ R, D.Local S f (facet P C)) (L' : Form) :
    D.Cost S (insert (f,mark L') S) (due D.a (line (1 : Vec Unit) (pack R h L)) 1 L') := by
  rw [show f = lc (fun _ : Unit => f) 1 by rw [lc_unit]]
  refine cost_due (base_line _) P _ (fun _ => hf) ?_
  simp only [line, pack, Finset.forall_mem_image, lc_unit, Finset.forall_mem_insert]
  exact ⟨hm,hb,ht⟩

theorem cost_mark (hc : Covers D.a R L L' z) (hf : M.aug f = 0)
    (hb : D.Local S f (base h)) (hm : D.Local S f (mark L))
    (ht : ∀ C ∈ R, D.Local S f (facet P C)) :
    D.Cost S (insert (f,mark L') S) z := by
  refine (cost_put hf hb hm ht L').mono (le_trans ?_ hc.2)
  refine integral_mono (Peak.fee_int D.B D.pos (base_line _) _) hc.1 (fun x => ?_)
  rw [Peak.fee_pack,gain]
  by_cases hx : x ∈ region D.a R
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    gcongr
    exact le_max_left ..
  · simp [hx]

theorem Gap.start {x} (hg : D.Gap S O g) (hx : Fresh x S) (ho : Fresh x O)
    (hl : ∀ y ∈ region D.a R, h ≤ L.level y) (L' : Form) :
    D.Gap (S ∪ put (M.X x) P (pack R h L)) (insert (M.X x, mark L') O)
      (g + price D.a R L L') := by
  let W := line (1 : Vec Unit) (pack R h L)
  have hi : Function.Injective (fun _ : Unit => x) := fun _ _ _ => rfl
  rw [← due_price L' hl]
  refine hg.increase ?_ ?_ (bill_limit D.B D.pos (base_line _) L')
  · simpa only [Function.comp_apply,W,run_line,lc_unit] using D.new_shift P W hi (fun _ => hx)
  · rw [Finset.union_insert,Finset.union_right_comm S]
    simpa only [Function.comp_apply,W,run_insert,run_line,lc_unit,Finset.union_insert] using
      D.new_shift P (insert (1,.mark L') W) hi (fun _ => hx.union ho)

end Market

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
