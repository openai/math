module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Margin

/-!
# The explicit resolution on site objects
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open CategoryTheory Filter Common Simplex
open BSDSpec.Kato (Γ Shelf)
open Nat (Primes)

variable {p q : Primes} {R : Type} [CommRing R] {M N : CRep R Γ} {n : ℕ}

variable {X Y : Site p}

/-! ### Iⁿ sections -/

abbrev Sections (M : CRep R Γ) (X : Site p) : Type := Shelf.sections (act M) X
abbrev Pad (M : CRep R Γ) (n : ℕ) (X : Site p) : Type :=
  Shelf.sections (spin (n := n) M) X

def atPad (x : P X) : Pad M n X →+ Col M n where
  toFun t := t.val x
  map_zero' := rfl
  map_add' _ _ := rfl

lemma atPad_act (t : Pad M n X) (g : Γ) (x : P X) :
    atPad (g • x) t = spin M g (atPad x t) := t.property g x

lemma atPad_ext {t u : Pad M n X} (h : ∀ x, atPad x t = atPad x u) : t = u :=
  Subtype.ext (funext h)

lemma atPad_fixed (t : Pad M n X) {x : P X} (h : B q x) : Fixed (I q) (atPad x t) :=
  fun _ hg => by rw [← atPad_act,h.fixed hg]

def subPad (i : Y ⟶ X) : Pad M n X →+ Pad M n Y :=
  ((Shelf.presheaf p (spin M)).map i.op).hom

lemma at_subPad (t : Pad M n X) (i : Y ⟶ X) (x) :
    atPad x (subPad i t) = atPad (pmap i x) t := rfl

def carry (f : M ⟶ N) : Pad M n X →+ Pad N n X :=
  ((Shelf.hom (shelf_proof p) (ch f) (fun _ _ => ch_spin ..)).hom.app (.op X)).hom

lemma at_carry (f : M ⟶ N) (t : Pad M n X) (x) :
    atPad x (carry f t) = ch f (atPad x t) := rfl

def up : Pad M n X →+ Pad M (n+1) X :=
  ((Shelf.hom (shelf_proof p) step (fun _ _ => step_spin ..)).hom.app (.op X)).hom

lemma at_up (t : Pad M n X) (x) :
    atPad x (up t) = step (atPad x t) := rfl

lemma carry_up (f : M ⟶ N) (t : Pad M n X) : carry f (up t) = up (carry f t) := by
  apply atPad_ext
  intro x
  rw [at_carry, at_up, at_up, at_carry, step_ch]

def file : Sections M X →+ Pad M 0 X :=
  ((Shelf.hom (shelf_proof p) (ρ := act M) aug (fun _ _ => (spin_aug ..).symm)).hom.app (.op X)).hom

lemma at_file (s : Sections M X) (x) : atPad x (file s) = aug (s.val x) := rfl

lemma file_inj : Function.Injective (file (M := M) (X := X)) := by
  intro s t h
  refine Subtype.ext (funext fun x => aug_inj ?_)
  rw [← at_file, ← at_file, h]

lemma up_file (s : Sections M X) : up (file s) = 0 :=
  atPad_ext fun _ => step_aug _

lemma exists_file (t : Pad M 0 X) (h : up t = 0) : ∃ s, file s = t := by
  have e (x) : step (atPad x t) = 0 := by rw [← at_up,h,map_zero]
  choose s hs using fun x => exists_aug (e x)
  have eqv (g : Γ) (x) : s (g • x) = M.ρ g (s x) := by
    apply aug_inj
    rw [hs, ← spin_aug, hs, atPad_act]
  exact ⟨⟨s,eqv⟩,atPad_ext hs⟩

/-! ### Q sections -/

abbrev Notes (M : CRep R Γ) (X : Site p) :=
  (q : Primes) → q ≠ p → (x : P X) → B q x → Note M q

structure Legible (z : P X → Col M 2) (t : Notes M X) : Prop where
  cycle (x) : step (z x) = 0
  act (g : Γ) (x) : z (g • x) = spin M g (z x)
  tracks (q h x hx) : Tracks (t q h x hx) (z x)
  turn (q h x hx) (g : Γ) (hg : g ∈ D q) :
    t q h (g • x) (B.smul hx hg) = turn hg (t q h x hx)
  clean : ∀ᶠ q in cofinite, ∀ h x hx, Clean (t q h x hx)

lemma legible_zero : Legible (M := M) (X := X) 0 (fun _ _ _ _ => 0) where
  cycle _ := map_zero _
  act _ _ := (map_zero _).symm
  tracks _ _ _ _ := tracks_zero
  turn _ _ _ _ _ _ := (map_zero _).symm
  clean := Eventually.of_forall (fun _ _ _ _ => clean_zero)

lemma Legible.sub {z w} {t u : Notes M X} (ht : Legible z t) (hu : Legible w u) :
    Legible (z-w) (fun q h x hx => t q h x hx - u q h x hx) where
  cycle x := by rw [Pi.sub_apply,map_sub,ht.cycle,hu.cycle,sub_self]
  act g x := by rw [Pi.sub_apply,Pi.sub_apply,map_sub,ht.act,hu.act]
  tracks _ _ _ _ := (ht.tracks ..).sub (hu.tracks ..)
  turn _ _ _ _ _ _ := by rw [map_sub,ht.turn,hu.turn]
  clean := (ht.clean.and hu.clean).mono fun _ h _ _ _ => (h.1 ..).sub (h.2 ..)

structure Mark (X : Site p) where
  q : Primes
  h : q ≠ p
  x : P X
  hx : B q x

def sheets (M : CRep R Γ) (X : Site p) :
    AddSubgroup ((P X → Col M 2) × ((m : Mark X) → Note M m.q)) :=
  bySub (fun a => Legible a.1 (fun q h x hx => a.2 ⟨q,h,x,hx⟩)) legible_zero
    (fun _ _ ht hu => ht.sub hu)

abbrev Sheet (M : CRep R Γ) (X : Site p) : Type := sheets M X

def ink (x : P X) : Sheet M X →+ Col M 2 where
  toFun t := t.val.1 x
  map_zero' := rfl
  map_add' _ _ := rfl

def margin (q : Primes) (h : q ≠ p) (x : P X) (hx : B q x) : Sheet M X →+ Note M q where
  toFun t := t.val.2 ⟨q,h,x,hx⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma okSheet (t : Sheet M X) : Legible (fun x => ink x t) (fun q h x hx => margin q h x hx t) :=
  t.property

lemma sheet_ext {t u : Sheet M X}
    (hi : ∀ x, ink x t = ink x u)
    (hm : ∀ q h x hx, margin q h x hx t = margin q h x hx u) : t = u :=
  Subtype.ext (Prod.ext (funext hi) (funext fun _ => hm ..))

def mkSheet (z : P X → Col M 2) (t : Notes M X) (h : Legible z t) : Sheet M X :=
  ⟨(z,fun m => t m.q m.h m.x m.hx),h⟩

def sheetHom {A : Type} [AddCommGroup A] (z : P X → A →+ Col M 2)
    (t : (q : Primes) → q ≠ p → (x : P X) → B q x → A →+ Note M q)
    (h : ∀ a, Legible (fun x => z x a) (fun q h x hx => t q h x hx a)) :
    A →+ Sheet M X where
  toFun a := mkSheet _ _ (h a)
  map_zero' := sheet_ext (fun x => map_zero (z x)) (fun _ _ _ _ => map_zero (t ..))
  map_add' a b := sheet_ext (fun x => map_add (z x) a b) (fun _ _ _ _ => map_add (t ..) a b)

def subSheet (i : Y ⟶ X) : Sheet M X →+ Sheet M Y :=
  sheetHom (fun x => ink (pmap i x))
    (fun q h _ hx => margin q h _ (hx.pmap i)) (fun t => {
      cycle _ := (okSheet t).cycle _
      act g x := (okSheet t).act g (pmap i x)
      tracks _ _ _ _ := (okSheet t).tracks ..
      turn q h _ hx g hg := (okSheet t).turn q h _ (hx.pmap i) g hg
      clean := (okSheet t).clean.mono fun _ h _ _ _ => h ..
    })

lemma ink_sub (t : Sheet M X) (i : Y ⟶ X) (x) :
    ink x (subSheet i t) = ink (pmap i x) t := rfl

lemma margin_sub (t : Sheet M X) (i : Y ⟶ X) (h x hx) :
    margin q h x hx (subSheet i t) = margin q h _ (hx.pmap i) t := rfl

def copySheet (f : M ⟶ N) : Sheet M X →+ Sheet N X :=
  sheetHom (fun x => (ch f).comp (ink x))
    (fun q h x hx => (forward f).comp (margin q h x hx)) (fun t => by
      simp only [AddMonoidHom.comp_apply]
      exact {
        cycle := fun x => by rw [step_ch,(okSheet t).cycle,map_zero]
        act := fun _ _ => by rw [(okSheet t).act,ch_spin]
        tracks := fun _ _ _ _ => ((okSheet t).tracks ..).map f
        turn := fun _ _ _ _ _ _ => by rw [(okSheet t).turn,forward_turn]
        clean := (okSheet t).clean.mono fun _ h _ _ _ => (h ..).map f
      })

lemma ink_copy (t : Sheet M X) (f : M ⟶ N) (x) : ink x (copySheet f t) = ch f (ink x t) := rfl

lemma margin_copy (t : Sheet M X) (f : M ⟶ N) (h x hx) :
    margin q h x hx (copySheet f t) = forward f (margin q h x hx t) := rfl

section

variable [DiscreteTopology M] [DiscreteTopology N]

def post : Pad M 1 X →+ Sheet M X :=
  sheetHom (fun x => step.comp (atPad x))
    (fun q _ x _ => (jot q).comp (atPad x)) (fun t => by
      simp only [AddMonoidHom.comp_apply]
      exact {
        cycle := fun _ => step_step _
        act := fun _ _ => by rw [atPad_act,step_spin]
        tracks := fun _ _ _ hx => ⟨_,atPad_fixed _ hx,rfl,rfl⟩
        turn := fun _ _ _ _ _ _ => by rw [atPad_act,turn_jot]
        clean := (eventually_all.mpr fun x => clean_eventually (atPad x t)).mono
          fun _ h _ x _ => h x
      })

lemma ink_post (t : Pad M 1 X) (x) : ink x (post t) = step (atPad x t) := rfl

lemma margin_post (t : Pad M 1 X) (h x hx) :
    margin q h x hx (post t) = jot q (atPad x t) := rfl

lemma post_up (t : Pad M 0 X) : post (up t) = 0 :=
  sheet_ext (fun _ => step_step _) (fun _ _ _ hx => jot_step (atPad_fixed t hx))

lemma copy_post (f : M ⟶ N) (t : Pad M 1 X) :
    copySheet f (post t) = post (carry f t) := by
  refine sheet_ext (fun x => ?_) (fun _ _ _ _ => rfl)
  rw [ink_copy, ink_post, ink_post, at_carry, step_ch]

end

/-! ### Gluing -/

private lemma legible_local {S : Sieve X} (hS : S ∈ J p X)
    {z} {t : Notes M X}
    (h : ∀ {Y} (i : Y ⟶ X), S i →
      Legible (fun y => z (pmap i y)) (fun q h _ hy => t q h _ (hy.pmap i))) :
    Legible z t where
  cycle x := by
    obtain ⟨_,i,hi,y,rfl⟩ := p_jointly hS x
    exact (h i hi).cycle y
  act g x := by
    obtain ⟨_,i,hi,y,rfl⟩ := p_jointly hS x
    exact (h i hi).act g y
  tracks q hq x hx := by
    obtain ⟨_,i,hi,y,hy,rfl⟩ := b_jointly hq hS hx
    exact (h i hi).tracks q hq y hy
  turn q hq x hx g hg := by
    obtain ⟨_,i,hi,y,hy,rfl⟩ := b_jointly hq hS hx
    exact (h i hi).turn q hq y hy g hg
  clean := by
    let A (q : Primes) : Sieve X := {
      arrows := fun _ i => ∀ hq y (hy : B q y), Clean (t q hq _ (hy.pmap i))
      downward_closed := fun hi g hq _ hy => hi hq _ (hy.pmap g)
    }
    filter_upwards [eventually_cover A S hS (fun i hi => (h i hi).clean)] with q ha hq x hx
    obtain ⟨_,i,hi,y,hy,rfl⟩ := b_jointly hq ha hx
    exact hi hq y hy

private lemma glueSheet {S : Sieve X} (h : S ∈ J p X)
    (d : ∀ {Y} (i : Y ⟶ X), S i → Sheet M Y)
    (hd : ∀ {Y Z W} (a : W ⟶ Y) (b : W ⟶ Z) {f : Y ⟶ X} {g : Z ⟶ X}
      (hf : S f) (hg : S g), a ≫ f = b ≫ g → subSheet a (d f hf) = subSheet b (d g hg)) :
    ∃! t : Sheet M X, ∀ {Y} (i : Y ⟶ X) (hi : S i), subSheet i t = d i hi := by
  have e : ∃ z : P X → Col M 2, ∀ {Y} (i : Y ⟶ X) hi y, z (pmap i y) = ink y (d i hi) :=
    glue (generic p) h (fun i hi y => ink y (d i hi))
      (fun {_ _ _} a b {_ _} hf hg eq w => congrArg (ink w) (hd a b hf hg eq))
  obtain ⟨z,hz⟩ := e
  choose t ht using fun q (hq : q ≠ p) =>
    glueB hq h (fun i hi y hy => margin q hq y hy (d i hi))
      (fun {_ _ _} a b {_ _} hf hg eq w hw => congrArg (margin q hq w hw) (hd a b hf hg eq))
  have ok : Legible z t := by
    refine legible_local h (fun i hi => ?_)
    rw [funext (hz i hi), show (fun q hq y (hy : B q y) => t q hq _ (hy.pmap i)) =
      (fun q hq y hy => margin q hq y hy (d i hi)) from ?_]
    · exact okSheet _
    · funext q hq y hy
      exact ht q hq i hi y hy
  refine ⟨mkSheet z t ok,
    fun i hi => sheet_ext (hz i hi) (fun q hq => ht q hq i hi),
    fun s hs => sheet_ext (fun x => ?_) (fun q hq x hx => ?_)⟩
  · obtain ⟨_,i,hi,y,rfl⟩ := p_jointly h x
    rw [← ink_sub,hs i hi,← hz]; rfl
  · obtain ⟨_,i,hi,y,hy,rfl⟩ := b_jointly hq h hx
    rw [← margin_sub _ i hq y hy,hs i hi,← ht]; rfl

abbrev AbSite (p : Primes) := Sheaf (J p) AddCommGrpCat.{0}

def preQ (p : Primes) (M : CRep R Γ) : (Site p)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := .of (Sheet M X.unop)
  map f := AddCommGrpCat.ofHom (subSheet f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma preQ_sheaf (p : Primes) (M : CRep R Γ) : Presheaf.IsSheaf (J p) (preQ p M) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget Ab)
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S h d hd
  exact glueSheet (M := M) h (fun i hi => d i hi) (fun {_ _ _} a b {_ _} hf hg e => hd a b hf hg e)

/-! ### Local lifting -/

private lemma exists_pad (b : Col M n) {s : Set Primes} {x : P X}
    (h : Neat q (holds b) s x) : ∃ t, atPad x t = b := by
  choose g hg using h.trans
  let a y := spin M (g y) b
  have tr (k : Γ) : a (k • x) = spin M k b := by
    let i := g (k • x)
    have hm : k⁻¹ * i ∈ MulAction.stabilizer Γ x := by
      change (k⁻¹ * g (k • x)) • x = x
      rw [mul_smul,hg,inv_smul_smul]
    have e : spin M (k⁻¹ * i) b = b := h.stab hm
    simpa [← spin_mul, i, a] using congrArg (spin M k) e
  have eqv (k : Γ) (y) : a (k • y) = spin M k (a y) := by
    obtain ⟨j,rfl⟩ := h.trans y
    rw [← mul_smul,tr,tr,spin_mul]
  have ax : a x = b := by simpa [spin_one] using tr 1
  exact ⟨⟨a,eqv⟩,ax⟩

variable [DiscreteTopology M]

lemma local_up (t : Pad M 1 X) (ht : post t = 0)
    (hq : q ≠ p) {x : P X} (hx : B q x) :
    ∃ (Y : Site p) (i : Y ⟶ X) (y : P Y), B q y ∧ pmap i y = x ∧
      ∃ u, up u = subPad i t := by
  have h : jot q (atPad x t) = 0 := by rw [← margin_post _ hq _ hx,ht,map_zero]
  obtain ⟨b,hb,db⟩ := jot_zero.mp h
  obtain ⟨Y,i,y,rfl,hy⟩ := refinement hx (holds b) (holds_open b)
    (fun g => hb g) ∅ Set.finite_empty
  obtain ⟨u,rfl⟩ := exists_pad b hy
  refine ⟨Y,i,y,hy.int,rfl,u,atPad_ext (fun z => ?_)⟩
  obtain ⟨g,rfl⟩ := hy.trans z
  rw [atPad_act, atPad_act, at_up, at_subPad,db]

lemma local_post (t : Sheet M X)
    (hq : q ≠ p) {x : P X} (hx : B q x) :
    ∃ (Y : Site p) (i : Y ⟶ X) (y : P Y), B q y ∧ pmap i y = x ∧
      ∃ u, post u = subSheet i t := by
  obtain ⟨b,hb,db,jb⟩ := (okSheet t).tracks q hq x hx
  have ae : ∀ᶠ r in cofinite, (∀ g, Clean (jot r (spin M g b))) ∧
      (∀ h z hz, Clean (margin r h z hz t)) := by
    filter_upwards [(okSheet t).clean, (eventually_all_finite (spin_finite b)).mpr
      (fun c _ => clean_eventually c)] with r h k
    exact ⟨fun g => k _ ⟨g,rfl⟩,h⟩
  obtain ⟨s,hs,good⟩ := (hasBasis_cofinite.eventually_iff).mp ae
  obtain ⟨Y,i,y,rfl,hy⟩ := refinement hx (holds b) (holds_open b)
    (fun g => hb g) s hs
  obtain ⟨u,rfl⟩ := exists_pad b hy
  have eq (z : P Y) : ink z (post u) = ink z (subSheet i t) := by
    obtain ⟨g,rfl⟩ := hy.trans z
    rw [(okSheet (post u)).act,(okSheet (subSheet i t)).act,ink_post,db,ink_sub]
  refine ⟨Y,i,y,hy.int,rfl,u,sheet_ext eq (fun r hr z hz => ?_)⟩
  by_cases bad : r ∈ insert q s
  · obtain ⟨rfl,g,hg,rfl⟩ := hy.integral r bad z hz
    rw [(okSheet (post u)).turn _ _ _ hy.int g hg,
      (okSheet (subSheet i t)).turn _ _ _ hy.int g hg, margin_post,jb,margin_sub]
  · obtain ⟨ha,hb'⟩ := good (show r ∈ sᶜ from fun h => bad (Set.mem_insert_of_mem _ h))
    have e := (okSheet (post u)).tracks r hr z hz
    rw [eq] at e
    refine Clean.unique ?_ ?_ e ((okSheet _).tracks ..)
    · obtain ⟨g,rfl⟩ := hy.trans z
      rw [margin_post,atPad_act]
      exact ha _
    · rw [margin_sub]
      exact hb' ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
