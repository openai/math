module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Shape

/-!
# Volumes

The volume line via differences of measurements, using certificate
arrays. Then fix one logarithmic measure in each finite space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

variable {X Y Z : Space G P} {c d e : Width}
  {A : Strip X c} {B : Strip X d} {C : Strip X e}

def Attained (A : Strip X c) (B : Strip X d) (x : H G) : Prop :=
  (∃ l, Avg₂ l x ∧ ∀ i j, Lower (A i) (B j) (l i j).val) ∧
  (∃ u, Avg₂ u x ∧ ∀ i j, Upper (A i) (B j) (u i j).val)

theorem Attained.unique {x y} (h : Attained A B x) (k : Attained A B y) : x = y := by
  obtain ⟨⟨_,a,l⟩,⟨_,b,u⟩⟩ := h
  obtain ⟨⟨_,a',l'⟩,⟨_,b',u'⟩⟩ := k
  exact le_antisymm (a.mono b' fun _ _ => (l ..).le (u' ..))
    (a'.mono b fun _ _ => (l' ..).le (u ..))

/-- Averaged cost between two families. -/
def w (A : Strip X c) (B : Strip X d) := Classical.epsilon (Attained A B)

open Raw in
private theorem attained (hx : FiniteSpace X) (ha : Belt A) (hb : Belt B) :
    Attained A B (w A B) := by
  apply Classical.epsilon_spec
  obtain ⟨a,fa⟩ := ha.fits
  obtain ⟨b,bb⟩ := hb.buffer
  obtain ⟨z,m,u⟩ := hx.bounds a b
  have u₀ (i j) : Upper (A i) (B j) z.val :=
    u.mono (fun _ l => fa l) (fun _ l => bb.inside l)
  obtain ⟨_,_,recog⟩ := hx.recognize b
  obtain ⟨L,S,φ,g,D,hd⟩ := ha.presentation
  obtain ⟨M,T,ψ,k,E,he⟩ := hb.presentation
  obtain ⟨F,r,s⟩ := recog ((g.left T).sub (k.right S))
  -- Internal test on the first plot domain.
  let test (U : Pack M) := (F ⊓ U.preimage p2).image p1
  let fee₀ (i : Dial G c) (j : Dial G d) (n : G.I) :=
    h (D.atDial i n) (test (E.atDial j) n)
  have low (i j) : Lower (A i) (B j) (fee (fee₀ i j)) := by
    rw [← (hd i).2, ← (he j).2]
    refine ⟨_,_,_,g.mono (hd i).1, Set.mapsTo_image .., test (E.atDial j), le_rfl, ?_⟩
    rintro x dx ⟨y,ey,hxy⟩
    simp only [test, Pack.image_body, Pack.inf_body]
    exact ⟨x.pair y,⟨r _ (by simp [(hd i).1 dx,(he j).1 ey]) (by simp [hxy]),by simp [ey]⟩,by simp⟩
  have high (i j) : Upper (A i) (B j.up) (fee (fee₀ i j)) := by
    refine Upper.by_plot (g.mono (hd i).1) (hd i).2.ge (test (E.atDial j)) le_rfl ?_
    simp only [test,Pack.image_body,Pack.inf_body, Pack.preimage_body]
    rintro _ dx ⟨x,⟨fx,ex⟩,rfl⟩
    have l := s _ (Pack.mem_prod.mpr ⟨(hd i).1 dx,(he j).1 ex⟩) fx
    have e : ψ (p2.run x) ∈ B j := (he j).2.le ⟨_,ex,rfl⟩
    simpa using bb.slide e l
  let p (i j) := rep (fun n => (fee₀ i j n).toReal)
  have hz (i j) := (low i j).le (u₀ i j)
  have hp (i j) : fee (fee₀ i j) = (p i j).val :=
    fee_real (fee_finite (hz i j))
  have mod (i j) : Moderate (p i j) := by
    refine Moderate.zero.sandwich m ?_ ?_
    · rw [← AddUnits.val_le_val,← hp]
      exact fee_nonneg _
    · rw [← AddUnits.val_le_val,← hp]; exact hz i j
  obtain ⟨x,hx⟩ := Avg₂.exists_of_repr (f := p)
    (fun n i j => (h (D.pack i n) (test (E.pack j) n)).toReal) (fun _ _ => rfl) mod
  simp only [hp] at low high
  exact ⟨x, ⟨p,hx,low⟩,_,hx.dn₂, fun i j => by simpa using high i j.dn⟩

private theorem w_le (hx : FiniteSpace X) (ha : Belt A) (hb : Belt B) (hc : Belt C) :
    w A C ≤ w A B + w B C := by
  obtain ⟨_,m,l⟩ := (attained hx ha hc).1
  obtain ⟨_,u,p⟩ := (attained hx ha hb).2
  obtain ⟨_,v,q⟩ := (attained hx hb hc).2
  exact m.le_add u v fun _ _ _ => (l ..).le ((p ..).trans (q ..))

private theorem w_ge_neg (hx : FiniteSpace X) (h : Above A B) (k : Above B C) (hc : Belt C) :
    w A (-B) + w B C ≤ w A C := by
  obtain ⟨_,m,r⟩ := (attained hx h.belt hc).2
  obtain ⟨_,u,p⟩ := (attained hx h.belt k.belt.neg).1
  obtain ⟨_,v,q⟩ := (attained hx k.belt hc).1
  refine m.up₁.ge_add u.up₂ v fun i j l =>
    (p i j.up).product (𝟙 _) (q j l) (r i.up l)
      (fun _ hx _ hy => h.slide hx hy) ?_ (fun _ _ hx => hx)
  intro x _ y hy e
  change x+y ∈ C l at e
  change -x ∈ B j.up
  have : -(x+y) ∈ (-C) l := by simpa
  simpa using k.neg_right.slide hy this

private theorem w_triangle (hx : FiniteSpace X) (h : Above A B) (k : Above B C) (hc : Belt C) :
    w A C = w A B + w B C := by
  have a := w_ge_neg hx h.neg_right k.neg_left hc
  rw [neg_neg] at a
  have b := w_le hx h.belt k.belt.neg hc
  exact le_antisymm (w_le hx h.belt k.belt hc) <| le_trans
    (add_le_add (le_of_add_le_add_right (a.trans b)) le_rfl) (w_ge_neg hx h k hc)

private theorem both_low (hx : FiniteSpace X) (ha : Belt A) (hb : Belt B) :
    ∃ C : Strip X narrow, Belt C ∧ Above A C ∧ Above B C := by
  obtain ⟨a,p⟩ := ha.buffer
  obtain ⟨b,q⟩ := hb.buffer
  obtain ⟨_,h,f⟩ := hx.low narrow (min a b)
  exact ⟨_,h,⟨_,p,f.mono (min_le_left ..)⟩,_,q,f.mono (min_le_right ..)⟩

def baseStrip (X : Space G P) : Strip X narrow := Classical.epsilon Belt

private theorem base_belt (hx : FiniteSpace X) : Belt (baseStrip X) :=
  Classical.epsilon_spec <| let ⟨_,h⟩ := hx.high narrow 0; ⟨_,h.belt⟩

theorem Above.trans (h : Above A B) (k : Above B C) : Above A C :=
  let ⟨_,p,f⟩ := h; let ⟨_,q,g⟩ := k
  ⟨_,p,fun _ _ hx => f (q.inside (j := 0) (g hx))⟩

/-- Log volume, normalized at one family. -/
def vol (A : Strip X c) : H G :=
  Classical.epsilon (fun v => ∃ C : Strip X narrow,
    Belt C ∧ Above A C ∧ Above (baseStrip X) C ∧ v = w A C - w (baseStrip X) C)

private theorem vol_eq (hx : FiniteSpace X) (h : Above A C) (k : Above (baseStrip X) C) (hc : Belt C) :
    vol A = w A C - w (baseStrip X) C := by
  have : ∃ D : Strip X narrow, Belt D ∧ Above A D ∧ Above (baseStrip X) D ∧
      vol A = w A D - w (baseStrip X) D :=
    @Classical.epsilon_spec _ (fun v => ∃ D : Strip X narrow, Belt D ∧ Above A D ∧
      Above (baseStrip X) D ∧ v = w A D - w (baseStrip X) D) <| let ⟨_,p,r,s⟩ := both_low hx h.belt k.belt; ⟨_,_,p,r,s,rfl⟩
  obtain ⟨D,p,r,s,t⟩ := this
  obtain ⟨E,he,i,j⟩ := both_low hx hc p
  calc
    _ = _ := t
    _ = _ := (add_sub_add_right_eq_sub _ _ (w D E)).symm
    _ = _ := by
      rw [← w_triangle hx r j he,← w_triangle hx s j he,
        w_triangle hx h i he,w_triangle hx k i he,add_sub_add_right_eq_sub]

theorem moderate_vol (hx : FiniteSpace X) (ha : Belt A) : Moderate (vol A) := by
  obtain ⟨_,p,r,s⟩ := both_low hx ha (base_belt hx)
  rw [vol_eq hx r s p]
  exact ((attained hx ha p).1.choose_spec.1.moderate).sub
    (attained hx s.belt p).1.choose_spec.1.moderate

theorem vol_difference (hx : FiniteSpace X) (h : Above A B) (hb : Belt B) :
    Attained A B (vol A - vol B) := by
  obtain ⟨_,p,r,s⟩ := both_low hx hb (base_belt hx)
  rw [vol_eq hx (h.trans r) s p,vol_eq hx r s p,sub_sub_sub_cancel_right,
    w_triangle hx h r p,add_sub_cancel_right]
  exact attained hx h.belt hb

theorem Attained.ge {x y} (h : Attained A B x)
    (k : ∀ i j, Lower (A i) (B j) y.val) : y ≤ x := by
  obtain ⟨_,m,t⟩ := h.2
  exact m.ge fun i j => (k i j).le (t i j)

theorem Attained.le {x y} (h : Attained A B x)
    (k : ∀ i j, Upper (A i) (B j) y.val) : x ≤ y := by
  obtain ⟨_,m,t⟩ := h.1
  exact m.le fun i j => (t i j).le (k i j)

theorem vol_mono (hx : FiniteSpace X) {D : Strip X c} (ha : Belt A) (hd : Belt D)
    (h : ∀ j, A j ⊆ D j.up) : vol A ≤ vol D := by
  obtain ⟨_,p,r,s⟩ := both_low hx ha hd
  obtain ⟨_,a,l⟩ := (vol_difference hx r p).1
  obtain ⟨_,b,u⟩ := (vol_difference hx s p).2
  exact (sub_le_sub_iff_right _).mp (a.mono b.up₁ fun i j =>
    (l i j).le ((u i.up j).mono (h i) (by rfl)))

/-! ## Isomorphisms -/

def glog (f : X ⟶ Y) := vol (push f (baseStrip X)) - vol (baseStrip X)

private theorem via_le (hx : FiniteSpace X) (hy : FiniteSpace Y)
    (f : X ⟶ Y) [IsIso f] (h : Above A B) (hb : Belt B) :
    vol A - vol B ≤ vol (push f A) - vol (push f B) := by
  obtain ⟨_,a,l⟩ := (vol_difference hx h hb).1
  obtain ⟨_,b,u⟩ := (vol_difference hy (h.push (covers_iso f)) (hb.push (covers_iso f))).2
  refine a.mono b fun i j => (l i j).le ((u i j).via f (fun _ hx => push_mem f hx) ?_)
  rintro _ ⟨_,hx,e⟩; exact (reflects_iso f).inj e ▸ hx

private theorem via_eq (hx : FiniteSpace X)
    (f : X ⟶ Y) [IsIso f] (h : Above A B) (hb : Belt B) :
    vol (push f A) - vol A = vol (push f B) - vol B := by
  rw [sub_eq_sub_iff_sub_eq_sub]
  refine le_antisymm ?_ (via_le hx (hx.iso f) f h hb)
  simpa [push_comp] using via_le (hx.iso f) hx (inv f)
    (h.push (covers_iso f)) (hb.push (covers_iso f))

theorem glog_eq (hx : FiniteSpace X) (f : X ⟶ Y) [IsIso f] (ha : Belt A) :
    glog f = vol (push f A) - vol A :=
  let ⟨_,p,r,s⟩ := both_low hx (base_belt hx) ha
  (via_eq hx f r p).trans (via_eq hx f s p).symm

theorem glog_comp (hx : FiniteSpace X) (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] [IsIso g] :
    glog (f ≫ g) = glog f + glog g := by
  rw [glog_eq (hx.iso f) g ((base_belt hx).push (covers_iso f)),push_comp]
  unfold glog
  abel

@[simp] theorem glog_id : glog (𝟙 X) = 0 := by simp [glog]

/-- Assemble a belt from a tower of increasingly high belts, pushed
through successive powers of N. Transvections by factors of N then
increase at most one step (modulo a high power of N). -/
private theorem stable (hx : FiniteSpace X) (N : X ⟶ X) (k : ℕ) (a : ℝ) :
    ∃ A : Strip X narrow, Belt A ∧
      ∀ f g : X ⟶ X, (∀ x, f x = x + N (g x)) → (∀ x, f (N x) = N (f x)) →
        ∀ j y, Level a y → ∀ x ∈ A j, ∃ z ∈ A j.up, ∃ t, f x + y = z + N^[k] t := by
  induction k generalizing a with
  | zero =>
    obtain ⟨A,h⟩ := hx.high narrow a
    exact ⟨_,h.belt,fun _ _ _ _ _ _ _ _ _ => ⟨_,h.zero,_, (zero_add _).symm⟩⟩
  | succ k ih =>
    obtain ⟨B,b⟩ := hx.high narrow a
    obtain ⟨d,s⟩ := b.fits
    obtain ⟨C,h,p⟩ := ih d
    refine ⟨_,b.belt.add (h.toShape.push N), ?_⟩
    rintro f g e v j y l _ ⟨x,bx,_,⟨w,cw,rfl⟩,rfl⟩
    obtain ⟨z,cz,t,r⟩ := p f g e v j (g x) ((s bx).map g) _ cw
    have u : N (f w) + N (g x) = N z + N (N^[k] t) := by rw [← map_add,r,map_add]
    refine ⟨_,Set.add_mem_add (b.slide bx l) (push_mem N cz),t,?_⟩
    rw [map_add,v,e x, Function.iterate_succ_apply', add_assoc (x+y),← u]
    abel

theorem glog_unipotent (hx : FiniteSpace X) (f : X ⟶ X) [IsIso f]
    (k : ℕ) (hk : ∀ x, (f - 𝟙 X)^[k] x = 0) : glog f = 0 := by
  obtain ⟨A,h,p⟩ := stable hx (f - 𝟙 X) k 0
  rw [glog_eq hx f h, sub_eq_zero]
  have b := h.push (covers_iso f)
  refine le_antisymm (vol_mono hx b h ?_) (vol_mono hx h b ?_)
  · rintro j _ ⟨_,hx,rfl⟩
    obtain ⟨_,hz,t,r⟩ := p f (𝟙 X) (by simp) (by simp) j 0 Level.zero _ hx
    rw [hk,add_zero,add_zero] at r
    exact r.symm ▸ hz
  · intro j x hx
    obtain ⟨_,hz,t,r⟩ := p (inv f) (-(inv f)) (by simp) (by simp) j 0 Level.zero x hx
    rw [hk,add_zero,add_zero] at r
    exact ⟨_,r.symm ▸ hz, inv_self_app f x⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
