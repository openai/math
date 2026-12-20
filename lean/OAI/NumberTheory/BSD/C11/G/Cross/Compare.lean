module
public import OAI.NumberTheory.BSD.C11.G.Cross.Cut

/-!
# Absolute crossing arguments

Pointwise in the family variables. No cohomology; compute the middle by
a positive grid presentation (local sections on the grid modulo global,
after allowing poles along the grid). Use two-grid restriction for comparison
and elementary interpolation to detect the middle on many parallel curves
of negative degree.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

/-- Curve division when residual degree positive and enough distinct cuts. -/
lemma cross_div [Absolute] [Basic] {L D : Line M.sp} {d e : ℤ} {z f}
    (h : Deg' L d) (h' : Deg' (L + D) (d + e)) (hd : 0 < d)
    (hz : z ∈ Γ' D) (hn : z ≠ 0) (hf : f ∈ Γ' (L + D))
    (C : Finset M.K) (hc : (C.card : ℤ) = e)
    (hzc : ∀ x ∈ C, z x = 0) (hfc : ∀ x ∈ C, f x = 0) :
    ∃ g ∈ Γ' L, g * z = f := by
  let ev : (M.K → k) →ₗ[k] (C → k) :=
    { toFun := fun g x => g x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have top : (Γ' (L + D)).map ev = ⊤ := eq_top_iff.mpr fun v _ =>
    Absolute.interpolate h' C (by omega) v
  have dim : Dim k ((Γ' (L + D)).map ev) e := by
    rw [top]
    exact (Dim.coords k C).top.adjust (by rw [Fintype.card_coe, hc])
  change f ∈ (Γ' L).map (LinearMap.mulRight k z)
  rw [(Absolute.curve_dim h hd).exactOn (Absolute.curve_dim h' (by omega)) _ ev dim _ _ rfl]
  · exact ⟨hf, funext fun x => hfc x x.property⟩
  · exact fun _ hg he => (Γ'.domain hg hz he).resolve_right hn
  · exact fun _ hg => ⟨ΓOn.mul hg hz, funext fun x => mul_eq_zero_of_right _ (hzc x x.property)⟩

namespace Grid
variable {p q : Vec} {m n : ℕ} {G : Grid p m} {H : Grid q n}
variable {L : Line surf.sp} {A : Mat} {a : Table m} {b : Table n}

/-- `a` extends on G and `b` extends on H by a common joint section,
after both augmentations, with a minus on the second. -/
def Match (G : Grid p m) (H : Grid q n) (L : Line surf.sp) (a : Table m) (b : Table n) : Prop :=
  ∃ f ∈ Γ' (L + G.cut + H.cut), G.along f = a * G.along H.z ∧ H.along f = -(b * H.along G.z)

lemma Match.swap (e : G.Match H L a b) : H.Match G L b a := by
  obtain ⟨f,hf,hg,hh⟩ := e
  refine ⟨-f, by rw [add_right_comm]; exact Submodule.neg_mem _ hf, ?_, ?_⟩
  · rw [map_neg, hh, neg_neg]
  · rw [map_neg, hg]

variable [Absolute] [MulFib] [Basic] [Curve.CoordAPI] [Curve.ThetaAPI]

lemma Good.pieces_div (hg : G.Good) (hx : area p q ≠ 0) (h : Form' L A)
    (hq : 0 < form A q) (hb : b ∈ H.pieces (L + G.cut))
    (hz : ∀ j y, G.On (H.path j y) → b j y = 0) :
    ∃ c ∈ H.pieces L, c * H.along G.z = b := by
  have hh (j) : ∃ u ∈ Γ' (L.pull (H.path j).hom), u * H.along G.z j = b j := by
    have h' := Absolute.degree (Absolute.step h G) (H.t j) q
    rw [Line.add_pull, form_add, form_toll] at h'
    obtain ⟨C,hm,hc⟩ := hg.cuts hx (H.t j)
    exact cross_div (Absolute.degree h _ _) h' hq ((H.along_mem G.z_mem) j)
      (hg.z_cross_ne hx _) (hb j) C hc
      (fun y hy => z_zero ((hm y).mp hy))
      (fun y hy => hz j y ((hm y).mp hy))
  choose c hc he using hh
  exact ⟨c,hc,funext he⟩

/-- Comparing positive presentations: every class has a match. -/
lemma Good.exists_match (hg : G.Good) (hx : area p q ≠ 0) (h : Form' L A)
    (hr : Rise A q n) (ha : a ∈ G.pieces L) :
    ∃ b ∈ H.pieces L, G.Match H L a b := by
  have he := pieces_mul ha (G.along_mem H.z_mem)
  rw [← hg.pd (Absolute.step h H) hr.pd] at he
  obtain ⟨f,hf,hg'⟩ := mem_exts.mp he
  rw [add_right_comm] at hf
  have hh := H.along_mem hf
  rw [pieces_cut] at hh
  obtain ⟨c,hc,e⟩ := hg.pieces_div hx h hr.pos hh (by
    intro j y hs
    obtain ⟨i,x,ex⟩ := hg.exists_path hs
    rw [along_apply, ← ex, ← along_apply G f, hg', Pi.mul_apply, Pi.mul_apply,
      along_apply, ex, z_path, mul_zero])
  exact ⟨-c, Submodule.neg_mem _ hc, f, hf, hg', by rw [neg_mul, neg_neg, e]⟩

lemma Good.match_zero (hh : H.Good) (hx : area p q ≠ 0)
    (ha : a ∈ G.pieces L) : G.Match H L a 0 ↔ a ∈ G.exts L := by
  simp only [Match, zero_mul, neg_zero]
  constructor
  · rintro ⟨f,hf,hg,hz⟩
    obtain ⟨g,hg',rfl⟩ := hh.divide hf hz
    have ha' := G.along_mem hg'
    rw [pieces_cut] at ha'
    exact mem_exts.mpr ⟨g, hg', pieces_cancel ha' ha (G.along_mem H.z_mem)
      (fun i => hh.z_cross_ne (swap_ne hx) (G.t i)) hg⟩
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_exts.mp h
    exact ⟨g * H.z, ΓOn.mul hg H.z_mem, rfl, by rw [along_mul, along_z, mul_zero]⟩

/-- Joint restriction still injective. -/
lemma Good.joint_inj (hg : G.Good) (hh : H.Good) (hx : area p q ≠ 0) (h : Form' L A)
    (hr : Rise A p m) {f} (hf : f ∈ Γ' (L + G.cut + H.cut))
    (h₁ : G.along f = 0) (h₂ : H.along f = 0) : f = 0 := by
  obtain ⟨g,hg',rfl⟩ := hh.divide hf h₂
  rw [hg.pos_inj h hr _ hg', zero_mul]
  exact pieces_cancel (G.along_mem hg') (Submodule.zero_mem _) (G.along_mem H.z_mem)
    (fun i => hh.z_cross_ne (swap_ne hx) (G.t i))
    (by rw [← along_mul, h₁, zero_mul])

end Grid

/-! ## Saturation in a negative direction -/
namespace Grid
variable {p q : Vec} {m n : ℕ} {G : Grid p m} {H : Grid q n}
variable {L : Line surf.sp} {A : Mat} {a : Table m} {b : Table n}

/-- Multiply pieces by a function from the level base for q. -/
def fromBase (G : Grid p m) (a : Table m) (q : Vec) : (M.K → k) →ₗ[k] Table m where
  toFun u := a * G.along (fun s => u (bar q s))
  map_add' u v := mul_add a (G.along (fun s => u (bar q s))) (G.along (fun s => v (bar q s)))
  map_smul' c u := mul_smul_comm c a (G.along (fun s => u (bar q s)))

lemma fromBase_mem {D} {u} (ha : a ∈ G.pieces L) (q : Vec) (hu : u ∈ Γ' D) :
    G.fromBase a q u ∈ G.pieces (L + D.pull (bar q).hom) :=
  pieces_mul ha (G.along_mem (Γ'.pull hu (bar q)))

lemma fromBase_mul (G : Grid p m) (a : Table m) (q : Vec) (u v) :
    G.fromBase a q (u * v) =
      G.fromBase a q u * G.along (fun s => v (bar q s)) :=
  (mul_assoc a (G.along (fun s => u (bar q s))) (G.along (fun s => v (bar q s)))).symm

lemma fromBase_one (G : Grid p m) (a : Table m) (q : Vec) :
    G.fromBase a q 1 = a :=
  mul_one a

private def single (q : Vec) (t : surf.K) : Grid q 1 := ⟨fun _ => t⟩

private lemma single_base (q : Vec) (t : surf.K) :
    (single q t).base = θ (Map.id - Map.const (bar q t)) := by
  rw [base, Fintype.sum_unique]
  rfl

private lemma single_z [Curve.CoordAPI] (q : Vec) (t : surf.K) :
    (single q t).z = (fun s => zeta (bar q s - bar q t)) := by
  rw [z_prod, Fintype.prod_unique]
  rfl

variable [Absolute] [MulFib] [Basic] [Curve.CoordAPI] [Curve.ThetaAPI]

/-- Multiplication by the negative grid divisor reflects extendability,
even after an auxiliary twist from the negative-direction base. -/
private lemma Good.saturate_cut (hg : G.Good) (hh : H.Good)
    (hx : area p q ≠ 0) (h : Form' L A) (hq : form A q < 0)
    {D} (hd : Rigid D) (ha : a ∈ G.pieces (L + D.pull (bar q).hom))
    (he : a * G.along H.z ∈ G.exts (L + D.pull (bar q).hom + H.cut)) :
    a ∈ G.exts (L + D.pull (bar q).hom) := by
  obtain ⟨f,hf,w⟩ := mem_exts.mp he
  rw [add_right_comm] at hf
  refine (hh.match_zero hx ha).mp ⟨f,hf,w,?_⟩
  rw [zero_mul, neg_zero]
  have hb := H.along_mem hf
  rw [pieces_cut, add_right_comm] at hb
  funext j
  obtain ⟨C,hm,hc⟩ := hg.cuts hx (H.t j)
  have hj := (mem_pieces.mp hb) j
  rw [Line.add_pull, path, along_col_zero hd, add_zero] at hj
  refine Absolute.zeros (Absolute.degree (Absolute.step h G) _ _) hj C
    (by rw [hc, form_add, form_toll]; exact add_lt_of_neg_left _ hq) ?_
  intro y hy
  have hs : G.On (H.path j y) := (hm y).mp hy
  obtain ⟨i,x,ex⟩ := hg.exists_path hs
  rw [along_apply, ← ex, ← along_apply G f, w, Pi.mul_apply, Pi.mul_apply,
    along_apply, ex, z_path, mul_zero]

/-- Multiplication by any nonzero section from the negative-direction base
reflects extendability. -/
lemma Good.saturate (hg : G.Good) (hp : Primitive q)
    (hx : area p q ≠ 0) (h : Form' L A) (hq : form A q < 0)
    (ha : a ∈ G.pieces L)
    {D} {n : ℕ} (hd : Deg' D n) {u} (hu : u ∈ Γ' D) (hn : u ≠ 0)
    (he : G.fromBase a q u ∈ G.exts (L + D.pull (bar q).hom)) :
    a ∈ G.exts L := by
  induction n generalizing D u with
  | zero =>
    rw [Int.natCast_zero] at hd
    obtain ⟨v,hv,e⟩ := Absolute.unit hd hu hn
    have := exts_mul he (Γ'.pull hv (bar q))
    rwa [← fromBase_mul, e, fromBase_one, Line.neg_pull, add_neg_cancel_right] at this
  | succ n ih =>
    rw [Nat.cast_succ] at hd
    obtain ⟨y,D',rfl,hd',v,hv,rfl⟩ := Absolute.peel hd (Int.natCast_nonneg _) hu hn
    obtain ⟨t,rfl⟩ := bar_surj hp y
    have hh : (single q t).Good := ⟨hp, fun _ _ _ => Subsingleton.elim _ _⟩
    exact ih hd' hv (fun e => hn (by rw [e, zero_mul]))
      (hg.saturate_cut hh hx h hq hd'.rigid (fromBase_mem ha q hv) (by
        rw [single_z, cut, single_base, add_assoc, ← Line.add_pull]
        rwa [fromBase_mul] at he))

/-! ## Interpolation on a negative grid -/

/-- For each element of the multiplier space construct the relation modulo extensions. -/
private lemma adjust (HH : H.Good) (hx : area p q ≠ 0)
    (h : Form' L A) (hr : Rise A p m)
    (ha : a ∈ G.pieces L) (hb : b ∈ H.pieces (L + G.cut))
    (he : ∀ i x j y, G.path i x = H.path j y → a i x = b j y)
    (u) (hu : u ∈ Γ' H.base) :
    ∃ v ∈ G.pieces L, G.fromBase a q u - v * G.along H.z ∈ G.exts (L + H.cut) := by
  have ht : (fun s => u (bar q s)) ∈ Γ' H.cut := Γ'.pull hu (bar q)
  have hb' := pieces_mul hb (H.along_mem ht)
  rw [pieces_cut, ← HH.pd (Absolute.step h G) hr.pd] at hb'
  obtain ⟨f,hf,w⟩ := mem_exts.mp hb'
  rw [add_right_comm] at hf
  have hf' : G.along f ∈ G.exts (L + H.cut) := mem_exts.mpr ⟨f,hf,rfl⟩
  have hb'' : G.fromBase a q u - G.along f ∈ G.pieces (L + H.cut) :=
    (G.pieces _).sub_mem (fromBase_mem ha q hu) (G.exts_le _ hf')
  obtain ⟨v,hv,e⟩ := HH.pieces_div (swap_ne hx) h hr.pos hb'' (by
    intro i x hs
    obtain ⟨j,y,ey⟩ := HH.exists_path hs
    change a i x * u (bar q (G.path i x)) - f (G.path i x) = 0
    rw [he i x j y ey.symm, ← ey, ← along_apply H f, w]
    exact sub_self _)
  exact ⟨v,hv, by rwa [e, sub_sub_cancel]⟩

/-- The interpolation principle: if `a` interpolates on sufficiently many
parallel curves of negative direction, then it extends globally. -/
lemma Good.interpolate (hg : G.Good) (hh : H.Good)
    (h : Form' L A) (hr : Rise A p m) (hq : form A q < 0)
    (hlt : m * form A p < n)
    (ha : a ∈ G.pieces L) (hb : b ∈ H.pieces (L + G.cut))
    (he : ∀ i x j y, G.path i x = H.path j y → a i x = b j y) :
    a ∈ G.exts L := by
  have hx := hr.trans hq
  have hd := Absolute.baseDeg H
  have hn := lt_of_le_of_lt (mul_nonneg (Int.natCast_nonneg _) hr.pos.le) hlt
  obtain ⟨u,hu,hne,hw⟩ := (Absolute.curve_dim hd hn).collide (G.pieces_dim h hr.pos) hlt
    (G.fromBase a q) (LinearMap.mulRight k (G.along H.z)) (G.exts (L + H.cut))
    (adjust hh hx h hr ha hb he)
  exact hg.saturate hh.prim hx h hq ha hd hu hne hw

end Grid

/-! ## Sample arrays and hit maps -/

variable {m : ℕ}

abbrev Sample (S : Fin m → Finset Tors) := (i : Fin m) × (S i)

def sample (S : Fin m → Finset Tors) : Table m →ₗ[k] (Sample S → k) where
  toFun a z := a z.1 z.2.val.pt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sample_apply (S : Fin m → Finset Tors) (a) (z) :
    sample S a z = a z.1 z.2.val.pt := rfl

namespace Grid
variable {p : Vec} {G : Grid p m} {L : Line surf.sp} {A : Mat}

def mark (G : Grid p m) {S : Fin m → Finset Tors} (z : Sample S) : surf.K :=
  G.path z.1 z.2.val.pt

lemma pieces_eq [Absolute] [Tors.PtAPI] (h : Form' L A)
    {S : Fin m → Finset Tors} (hs : ∀ i, form A p < (S i).card)
    {a b} (ha : a ∈ G.pieces L) (hb : b ∈ G.pieces L)
    (he : sample S a = sample S b) : a = b := by
  funext i
  classical
  apply curve_eq (Absolute.degree h (G.t i) p) (ha i) (hb i) ((S i).image Tors.pt)
  · rw [Finset.card_image_of_injective _ Tors.pt_injective]
    exact hs i
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  exact congrFun he ⟨i,z,hz⟩

end Grid

namespace Net
variable {p q : Bool → Vec}

abbrev pg (R : Net p q) (a) := (R.P a).grid
abbrev ng (R : Net p q) (b) := (R.N b).grid

def joint (R : Net p q) (L : Line surf.sp) : Line surf.sp :=
  L + (R.pg false).cut + (R.pg true).cut

open scoped Classical in
def hit (R : Net p q) (a b) (z : Sample (R.sn b)) : Option (Sample (R.sp a)) :=
  if h : ∃ w : Sample (R.sp a), (R.pg a).mark w = (R.ng b).mark z then some h.choose else none

def castHit (R : Net p q) (a b : Bool) (u : Table R.m) (z : Sample (R.sn b)) : k :=
  (R.hit a b z).elim 0 (sample (R.sp a) u)

lemma castHit_zero (R : Net p q) (a b) : R.castHit a b 0 = 0 := by
  funext z; rw [castHit, map_zero]; cases R.hit a b z <;> rfl

variable {R : Net p q} {a b : Bool}

lemma hit_spec {z w} (h : R.hit a b z = some w) :
    (R.pg a).mark w = (R.ng b).mark z := by
  unfold hit at h
  split at h
  · rename_i hx; cases h; exact hx.choose_spec
  · cases h

lemma castHit_off (u) {z} (h : ¬ (R.pg a).On ((R.ng b).mark z)) :
    R.castHit a b u z = 0 := by
  rw [castHit]
  cases he : R.hit a b z
  · rfl
  · rw [← hit_spec he] at h
    exact (h ((R.pg a).on_path ..)).elim

namespace Fits
variable [MulFib] [Tors.PtAPI] {L : Line surf.sp} {A : Mat}

lemma castHit_on (hr : R.Fits A) (u) {z i x}
    (h : (R.pg a).path i x = (R.ng b).mark z) : R.castHit a b u z = u i x := by
  have hx : (R.ng b).On ((R.pg a).path i x) := by
    rw [h]; exact (R.ng b).on_path ..
  obtain ⟨t,ht,rfl⟩ := hr.sp_marked hx
  have he : ∃ w : Sample (R.sp a), (R.pg a).mark w = (R.ng b).mark z :=
    ⟨⟨i,t,ht⟩, h⟩
  obtain ⟨hi,hx⟩ := (hr.gp a).unique (he.choose_spec.trans h.symm)
  rw [castHit, hit, dite_eq_left he, Option.elim_some, sample_apply, hx, hi]

/-- Hit compatibility all along the comparison, modulo negative frame pieces. -/
lemma castHit_diff (hr : R.Fits A) (b) {u v}
    (h : (R.pg false).Match (R.pg true) L u v) :
    R.castHit false b u - R.castHit true b v ∈
      ((R.ng b).pieces (R.joint L)).map (sample (R.sn b)) := by
  obtain ⟨f,hf,h₁,h₂⟩ := h
  refine ⟨_, (R.ng b).along_mem hf, ?_⟩
  funext z
  have hn := hr.no_tri b (s := (R.ng b).mark z) ((R.ng b).on_path ..)
  change f ((R.ng b).mark z) = _ - _
  rcases hr.sn_cross z.2.property with hz | hz
  · change (R.pg false).On ((R.ng b).mark z) at hz
    obtain ⟨i,x,he⟩ := (hr.gp false).exists_path hz
    rw [castHit_off _ (hn hz), sub_zero, hr.castHit_on _ he,
      ← he, ← Grid.along_apply _ f, h₁, Pi.mul_apply, Pi.mul_apply,
      Grid.along_apply, he, Grid.z_one (hn hz), mul_one]
  · change (R.pg true).On ((R.ng b).mark z) at hz
    have hno : ¬ (R.pg false).On ((R.ng b).mark z) := fun h => hn h hz
    obtain ⟨i,x,he⟩ := (hr.gp true).exists_path hz
    rw [castHit_off _ hno, zero_sub, hr.castHit_on _ he,
      ← he, ← Grid.along_apply _ f, h₂, Pi.neg_apply, Pi.neg_apply,
      Pi.mul_apply, Pi.mul_apply, Grid.along_apply, he, Grid.z_one hno, mul_one]

variable [Absolute] [Basic] [Curve.CoordAPI] [Curve.ThetaAPI]

/-- Exact kernel determination for hits from the first positive frame. -/
lemma castHit_kernel (hr : R.Fits A) (h : Form' L A) (b)
    {u} (hu : u ∈ (R.pg false).pieces L) :
    R.castHit false b u ∈ ((R.ng b).pieces (R.joint L)).map (sample (R.sn b)) ↔
      u ∈ (R.pg false).exts L := by
  refine ⟨?_, fun he => ?_⟩
  case refine_2 =>
    have hm := ((hr.gp true).match_zero hr.cross hu).mpr he
    simpa only [castHit_zero, sub_zero] using hr.castHit_diff b hm
  rintro ⟨d,hd,w⟩
  obtain ⟨c,hc,hcd⟩ := (hr.gp true).pieces_div (hr.trans true b) (Absolute.step h (R.pg false))
    (form_PD (hr.rise false).pd (hr.gn b).prim) hd (by
      intro j y hs
      obtain ⟨z,hz,rfl⟩ := hr.sn_marked hs
      have hn := hr.no_tri b ((R.ng b).on_path j z.pt)
      exact (congrFun w ⟨j,z,hz⟩).trans (castHit_off _ fun h => hn h hs))
  refine (hr.gp false).interpolate (hr.gn b) h (hr.rise false) (hr.neg b) (hr.many false)
    hu hc ?_
  intro i x j y he
  have hs : (R.pg false).On ((R.ng b).path j y) := by rw [← he]; exact Grid.on_path ..
  have hn := hr.no_tri b ((R.ng b).on_path j y) hs
  obtain ⟨z,hz,rfl⟩ := hr.sn_marked hs
  have : d j z.pt = u i x := (congrFun w ⟨j,z,hz⟩).trans (hr.castHit_on u he)
  rw [← this, ← hcd, Pi.mul_apply, Pi.mul_apply, Grid.along_apply, Grid.z_one hn, mul_one]

end Fits
end Net
end OAI.NumberTheory.BSD.C11.G.Cross
