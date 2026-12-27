module
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Arc


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P2.Rect.ProlongProof
open Arc

variable {C : Type*} [Category* C] [Preadditive C]
variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
  {o : W}
  {V : P ⥤ C}
  {a b c d a' b' c' d' a'' b'' c'' d'' : P}

/-! ## Constructing the full slot and evaluations -/

/-- Full slots via a compatible family of quotient presentations. -/
structure Book (o : W) (V : P ⥤ C) where
  bin : Binary o V
  S {a b : P} : a ≤ b → C
  read {a b c d : P} (t : Tile a b c d) : V.obj d ⟶ S t.ab
  nat {a b c d c' d' : P} (t : Tile a b c d) (u : Tile a b c' d')
      (h : c ≤ c') :
    V.go (t.of_le u h).bd ≫ read u = read t
  read_zero {a b c d : P} (t : Tile a b c d) :
    V.go t.cd ≫ read t = 0
  exact_read {a b c d : P} (t : Tile a b c d) :
    0 ≤ mass c + o → Ses (V.go t.cd) (read t)

attribute [reassoc] Book.nat Book.read_zero

def Cal (B : Book o V) (z : Zoom P o) : Prop :=
  ∀ {a b : P} (h : a ≤ b), let R := z.atSlot h
    ∃ e : V.obj R.s = B.S h, V.go R.fromRep.bd ≫ B.read R.fromSlot = eqToHom e

section
variable (H : Binary o V) (R : RepSlot o a b)

theorem anchor
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o : W} {a b c d : P} (R : RepSlot o a b)
    (t : Tile a b c d) : Tile R.r R.s (c ⊔ R.c) (d ⊔ R.d) :=
  R.fromRep.trans (R.fromSlot.of_le (t.sup R.fromSlot) le_sup_right)

/-- Project to the critical representative after inclusive shift. -/
def readAt (t : Tile a b c d) : V.obj d ⟶ V.obj R.s :=
  V.go le_sup_left ≫ (H.duo (anchor R t).flip R.critical).snd

theorem readAt_nat (t : Tile a b c d) (u : Tile a b c' d') (h : c ≤ c') :
    V.go (t.of_le u h).bd ≫ readAt H R u = readAt H R t := by
  have h₁ : c ⊔ R.c ≤ c' ⊔ R.c := sup_le_sup h le_rfl
  have h₂ := ((anchor R t).of_le (anchor R u) h₁).bd
  have g := (H.duo (anchor R t).flip R.critical).snd_natural
    (H.duo (anchor R u).flip R.critical) (V.go h₁) (𝟙 _) (V.go h₂)
      (by simp) (by simp)
  rw [comp_id] at g
  simp [readAt,g]

theorem readAt_zero (t : Tile a b c d) : V.go t.cd ≫ readAt H R t = 0 := by
  rw [readAt, V.go_go_assoc,
    V.go_via_assoc _ le_sup_left (anchor R t).cd, Duo.lr,comp_zero]

theorem readAt_exact (t : Tile a b c d) (w : 0 ≤ mass c + o) :
    Ses (V.go t.cd) (readAt H R t) := by
  obtain ⟨_,_,k,m⟩ := critical_tile t.cd w
  apply (H.duo k.flip m).ses_of_iso _ (readAt_zero ..)
  rw [readAt, V.go_go_assoc]
  exact (H.duo (k.trans (t.of_le (t.sup R.fromSlot) le_sup_left)).flip m).exchange _

theorem readAt_cal :
    V.go R.fromRep.bd ≫ readAt H R R.fromSlot = 𝟙 _ := by
  rw [readAt, V.go_go_assoc, Duo.rr]

include H in
theorem book (z : Zoom P o) : ∃ B : Book o V, Cal B z :=
  ⟨{ bin := H
     S := fun h => V.obj (z.atSlot h).s
     read := fun t => readAt H (z.atSlot t.ab) t
     nat := fun t u => readAt_nat H _ t u
     read_zero := fun t => readAt_zero H _ t
     exact_read := fun t => readAt_exact H _ t },
    fun _ => ⟨rfl, readAt_cal H _⟩⟩

end

/-! ## Slot arrows -/

namespace Book

variable (B : Book o V)

theorem epi_read
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o : W} {V : P ⥤ C} {a b c d : P} (B : Book o V)
    (t : Tile a b c d) (w : 0 ≤ mass c + o) :
    Epi (B.read t) := (B.exact_read t w).epi

def Ok (h : a ≤ b) (h' : a' ≤ b') (f : B.S h ⟶ B.S h')
    {c d c' d' : P} (t : Tile a b c d) (u : Tile a' b' c' d')
    (r : d ≤ d') : Prop :=
  B.read t ≫ f = V.go r ≫ B.read u

theorem ok_lift
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o : W} {V : P ⥤ C} {a b c d a' b' c' d' : P} (B : Book o V)
    (t : Tile a b c d) (u : Tile a' b' c' d')
    (l : c ≤ c') (r : d ≤ d') (w : 0 ≤ mass c + o) :
    ∃ f, B.Ok t.ab u.ab f t u r :=
  (B.exact_read t w).desc _ (by rw [V.go_go_assoc,V.go_via_assoc _ l u.cd,
    B.read_zero,comp_zero])

theorem ok_down
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o : W} {V : P ⥤ C} {a b c d a' b' c' d' : P} (B : Book o V)
    (t : Tile a b c d) (u : Tile a' b' c' d')
    {x y x' y' : P} (T : Tile a b x y) (U : Tile a' b' x' y')
    (m : c ≤ x) (n : c' ≤ x') (r : d ≤ d') {R : y ≤ y'}
    {f : B.S t.ab ⟶ B.S u.ab} (hf : B.Ok _ _ f T U R) :
    B.Ok _ _ f t u r := by
  unfold Ok at *
  rw [← B.nat t T m,assoc,hf,← B.nat u U n,V.go_go_assoc,V.go_go_assoc]

theorem ok_transfer (t : Tile a b c d) (u : Tile a' b' c' d')
    {x y x' y' : P} (T : Tile a b x y) (U : Tile a' b' x' y')
    (w : 0 ≤ mass x + o) (l : c ≤ c') (r : d ≤ d') (L : x ≤ x') {R : y ≤ y'}
    {f : B.S t.ab ⟶ B.S u.ab} (hf : B.Ok _ _ f T U R) :
    B.Ok _ _ f t u r := by
  obtain ⟨g,G⟩ := B.ok_lift (t.sup T) (u.sup U) (sup_le_sup l L)
    (sup_le_sup r R) (width_mp w le_sup_right)
  have h := B.ok_down T U (t.sup T) (u.sup U) le_sup_right le_sup_right R G
  have e := B.epi_read T w
  have : f = g := (cancel_epi (B.read T)).mp (Eq.trans hf (Eq.symm h))
  rw [this]
  exact B.ok_down t u _ _ le_sup_left le_sup_left r G

omit [Flexible P] in
theorem subpad {p : P} (off : Off (d - c) p) (l : c ≤ a) (h : a ≤ b) (r : b ≤ d) :
    Tile a b (a+p) (b+p) :=
  (off.mono_left (sub_nonneg.mpr h) (sub_le_sub r l)).tile_add

theorem exists_map (h : a ≤ b) (h' : a' ≤ b') (l : a ≤ a') (r : b ≤ b') :
    ∃ f : B.S h ⟶ B.S h', ∀ {c d c' d' : P} (t : Tile a b c d) (u : Tile a' b' c' d'),
      c ≤ c' → ∀ R, B.Ok _ _ f t u R := by
  obtain ⟨p,off,w⟩ := fresh_wide o a (sub_nonneg.mpr (h.trans r))
  have T := subpad off le_rfl h r
  have U := subpad off l h' le_rfl
  obtain ⟨f,hf⟩ := B.ok_lift T U (add_le_add_left l _) (add_le_add_left r _) w
  exact ⟨f, fun t u L R => B.ok_transfer t u T U w L R (add_le_add_left l _) hf⟩

def map (h : a ≤ b) (h' : a' ≤ b') (l : a ≤ a') (r : b ≤ b') :
    B.S h ⟶ B.S h' := (B.exists_map h h' l r).choose

@[reassoc] theorem read_map
    (t : Tile a b c d) (u : Tile a' b' c' d')
    (l : a ≤ a') (r : b ≤ b') (L : c ≤ c') (R : d ≤ d') :
    B.read t ≫ B.map t.ab u.ab l r = V.go R ≫ B.read u :=
  (B.exists_map t.ab u.ab l r).choose_spec t u L R

@[simp] theorem map_id (h : a ≤ b) : B.map h h le_rfl le_rfl = 𝟙 _ := by
  obtain ⟨_,_,t,w⟩ := wide_tile o h
  have := B.epi_read t w
  rw [← cancel_epi (B.read t),B.read_map t t le_rfl le_rfl le_rfl le_rfl]
  simp

@[reassoc (attr := simp)] theorem map_map
    (h : a ≤ b) (h' : a' ≤ b') (g : c ≤ d)
    (l : a ≤ a') (r : b ≤ b') (L : a' ≤ c) (R : b' ≤ d) :
    B.map h h' l r ≫ B.map h' g L R = B.map h g (l.trans L) (r.trans R) := by
  obtain ⟨p,off,w⟩ := fresh_wide o a (sub_nonneg.mpr (h.trans (r.trans R)))
  have t := subpad off le_rfl h (r.trans R)
  have t' := subpad off l h' R
  have u := subpad off (l.trans L) g le_rfl
  have := B.epi_read t w
  rw [← cancel_epi (B.read t), B.read_map_assoc t t' l r
    (add_le_add_left l _) (add_le_add_left r _),
    B.read_map t' u L R (add_le_add_left L _) (add_le_add_left R _),
    V.go_go_assoc, B.read_map t u (l.trans L) (r.trans R)
      (add_le_add_left (l.trans L) _) (add_le_add_left (r.trans R) _)]

def eval (h : a ≤ b) : V.obj b ⟶ B.S h := B.read (.refl h)

@[reassoc] theorem eval_zero
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o : W} {V : P ⥤ C} {a b : P} (B : Book o V)
    (h : a ≤ b) : V.go h ≫ B.eval h = 0 :=
  B.read_zero _

@[reassoc] theorem eval_map (h : a ≤ b) (g : c ≤ d) (l : a ≤ c) (r : b ≤ d) :
    B.eval h ≫ B.map h g l r = V.go r ≫ B.eval g :=
  B.read_map (.refl h) (.refl g) l r l r

theorem eval_ses
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o : W} {V : P ⥤ C} {a b : P} (B : Book o V)
    (h : a ≤ b) (w : 0 ≤ mass a + o) : Ses (V.go h) (B.eval h) :=
  B.exact_read _ w

theorem excision (t : Tile a b c d) : IsIso (B.map t.ab t.cd t.ac t.bd) := by
  obtain ⟨_,_,u,w⟩ := wide_tile o t.cd
  apply (B.exact_read (t.trans u) w).isIso_of_desc (B.exact_read u w)
  simpa using B.read_map (t.trans u) u t.ac t.bd le_rfl le_rfl

theorem crit_read
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
    {o : W} {V : P ⥤ C} {a b c d : P} (B : Book o V)
    (t : Tile a b c d) (w : mass c + o = 0) : IsIso (B.read t) := by
  obtain ⟨j,p,s⟩ := B.exact_read t w.ge
  refine ⟨j,?_,s.rr⟩
  simpa [(B.bin.zero c w.le).eq_of_tgt p 0] using s.total

theorem crit_eval (h : a ≤ b) (w : mass (b-a) = (mass b + o)⁺) : IsIso (B.eval h) := by
  obtain ⟨p,g,m⟩ := fresh (sub_nonneg.mpr h) (negPart_nonneg (mass b + o))
  have t := g.tile_add
  rw [eval, ← B.nat (.refl h) t t.ac]
  apply iso_comp (B.bin.same _ _) (B.crit_read t _)
  · rw [width_add,m, ← sub_eq_iff_eq_add.mp (posPart_sub_negPart _),
      posPart_eq_self.mpr (posPart_nonneg _)]
  · rw [width_add,m,cap_iff'.mp w, neg_add_cancel]

theorem slot_zero (h : a ≤ b) (w : mass (b-a) = 0) : IsZero (B.S h) := by
  obtain ⟨l,r,t,m⟩ := wide_tile o h
  have e := B.bin.same t.cd (by
    have := gain o l r
    rw [t.diff,w] at this
    rw [sub_eq_zero.mp this.symm])
  have z : B.read t = 0 := by rw [← cancel_epi (V.go t.cd), B.read_zero, comp_zero]
  have := B.epi_read t m
  exact (IsZero.iff_id_eq_zero _).mpr (by rw [← cancel_epi (B.read t), comp_zero, comp_id,z])

/-- Quotient sequence of a flag. -/
theorem flag {X Y Z U T R : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {p : Y ⟶ U} {q : Z ⟶ T} {r : Z ⟶ R}
    {i : U ⟶ T} {j : T ⟶ R}
    (hp : Ses f p) (hq : Ses (f ≫ g) q) (hr : Ses g r)
    (hi : p ≫ i = g ≫ q) (hj : q ≫ j = r) : Ses i j := by
  have := hp.epi
  have := hr.splitMono
  have mi : IsSplitMono i := by
    obtain ⟨s,hs⟩ := hq.desc (retraction g ≫ p) (by simp [hp.zero])
    exact .mk' ⟨s,by rw [← cancel_epi p,← assoc,hi,assoc,hs]; simp⟩
  have := splitEpi_right q j (by rw [hj]; exact hr.splitEpi)
  have := hq.splitEpi
  apply ses_of_lift
  · rw [← cancel_epi p,← assoc,hi,assoc,hj,hr.zero,comp_zero]
  · intro a ha
    obtain ⟨u,hu⟩ := hr.lift (a ≫ section_ q) (by simp [← hj,ha])
    exact ⟨u ≫ p,by rw [assoc,hi,← assoc,hu]; simp⟩

def inc (h : a ≤ b) (g : b ≤ c) : B.S h ⟶ B.S (h.trans g) := B.map h _ le_rfl g
def drop (h : a ≤ b) (g : b ≤ c) : B.S (h.trans g) ⟶ B.S g := B.map _ g h le_rfl

theorem slot_ses (h : a ≤ b) (g : b ≤ c) : Ses (B.inc h g) (B.drop h g) := by
  obtain ⟨p,off,w⟩ := fresh_wide o a (sub_nonneg.mpr (h.trans g))
  have t := subpad off le_rfl h g
  have u := subpad off h g le_rfl
  have v := off.tile_add
  apply flag (B.exact_read t w) (q := B.read v) _
    (B.exact_read u (width_mp w t.cd))
  · exact B.read_map t v le_rfl g le_rfl u.cd
  · simpa [drop] using B.read_map v u h le_rfl t.cd le_rfl
  · rw [V.go_go]; exact B.exact_read v w

/-! ## Projection to the obstruction -/

section
variable (h : a ≤ b) (g : b ≤ c) (w : mass (b-a) = (mass a + o)⁻)
include w

/-- Split the full slot along the cap slot, using sections for
the complementary shallow portion. -/
theorem complement : ∃ j : B.S g ⟶ B.S (h.trans g),
    B.eval g ≫ j = B.eval (h.trans g) ∧ Epi (B.eval g) ∧ Duo (B.inc h g) j := by
  have u := cap_iff.mp w
  have s := B.eval_ses g (by rw [u]; exact posPart_nonneg _)
  have := s.epi
  have := B.bin.same h (by rw [u,posPart_eq_self.mpr (posPart_nonneg _)])
  obtain ⟨j,k⟩ := s.desc (B.eval (h.trans g)) (by
    rw [← cancel_epi (V.go h),V.go_go_assoc,B.eval_zero,comp_zero])
  refine ⟨j,k,s.epi,(B.slot_ses h g).duo j ?_⟩
  have t : j ≫ B.drop h g = 𝟙 _ := by
    rw [← cancel_epi (B.eval g),← assoc,k,drop,B.eval_map]
    simp
  rw [t]
  infer_instance

theorem proj_exists : ∃ p, B.inc h g ≫ p = 𝟙 _ ∧ B.eval (h.trans g) ≫ p = 0 := by
  obtain ⟨j,k,e,t⟩ := B.complement h g w
  exact ⟨t.fst,t.ll,by rw [← k,assoc,t.rl,comp_zero]⟩

theorem proj_ext {T : C} {f f' : B.S (h.trans g) ⟶ T}
    (hi : B.inc h g ≫ f = B.inc h g ≫ f')
    (he : B.eval (h.trans g) ≫ f = B.eval (h.trans g) ≫ f') : f = f' := by
  obtain ⟨j,k,e,t⟩ := B.complement h g w
  rw [← k,assoc,assoc,cancel_epi] at he
  exact t.desc_ext hi he

end

variable (z : Zoom P o)

abbrev obsObj (a : P) : C := B.S (z.le_top a)

/-- Projection at a top covering the chosen cap. -/
def proj (g : z.top a ≤ b) : B.S ((z.le_top a).trans g) ⟶ B.obsObj z a :=
  (B.proj_exists _ g (z.cap a)).choose

@[reassoc] theorem inc_proj (g : z.top a ≤ b) : B.inc _ g ≫ B.proj z g = 𝟙 _ :=
  (B.proj_exists _ g (z.cap a)).choose_spec.1

@[reassoc] theorem eval_proj (g : z.top a ≤ b) : B.eval _ ≫ B.proj z g = 0 :=
  (B.proj_exists _ g (z.cap a)).choose_spec.2

theorem proj_nat (g : z.top a ≤ b) (r : b ≤ c) :
    B.inc _ r ≫ B.proj z (g.trans r) = B.proj z g := by
  apply B.proj_ext _ g (z.cap a)
  · rw [← assoc,B.inc_proj]
    rw [inc,inc,B.map_map]; exact B.inc_proj ..
  · rw [B.eval_proj,inc,B.eval_map_assoc,B.eval_proj,comp_zero]

/-- The general connecting map. -/
def connect (h : a ≤ b) (l : a ≤ c) : B.S h ⟶ B.obsObj z c :=
  B.map h _ l le_sup_left ≫ B.proj z le_sup_right

theorem connect_eq (h : a ≤ b) (l : a ≤ c) (r : b ≤ d) (g : z.top c ≤ d) :
    B.connect z h l = B.map h _ l r ≫ B.proj z g := by
  rw [connect,← B.proj_nat z _ (sup_le r g),inc,B.map_map_assoc]

@[reassoc] theorem connect_cap (a : P) : B.connect z (z.le_top a) le_rfl = 𝟙 _ := by
  rw [B.connect_eq z _ _ le_rfl le_rfl]
  exact B.inc_proj ..

@[reassoc] theorem eval_connect (h : a ≤ b) (l : a ≤ c) :
    B.eval h ≫ B.connect z h l = 0 := by
  rw [connect,B.eval_map_assoc,B.eval_proj,comp_zero]

@[reassoc] theorem map_connect (h : a ≤ b) (g : c ≤ d) (l : a ≤ c) (r : b ≤ d) (j : c ≤ c') :
    B.map h g l r ≫ B.connect z g j = B.connect z h (l.trans j) := by
  rw [connect,B.map_map_assoc]; exact (B.connect_eq ..).symm

theorem connect_connect (h : a ≤ b) (l : a ≤ c) (j : c ≤ c') :
    B.connect z h l ≫ B.connect z (z.le_top c) j = B.connect z h (l.trans j) := by
  have g : z.top c ≤ b ⊔ z.top c := le_sup_right
  have k := (z.le_top c).trans g
  rw [← B.map_connect z h k l le_sup_left j, ← B.map_connect z h k l le_sup_left le_rfl,assoc]
  apply congrArg
  apply B.proj_ext (z.le_top c) g (z.cap c)
  · rw [inc,B.map_connect_assoc,B.map_connect,B.connect_cap,id_comp]
  · rw [B.eval_connect_assoc,B.eval_connect,zero_comp]

theorem crit_connect (h : a ≤ b) (w : mass (b-a) = (mass a + o)⁻) :
    IsIso (B.connect z h le_rfl) := by
  have g : b ≤ b ⊔ z.top a := le_sup_left
  have r : z.top a ≤ b ⊔ z.top a := le_sup_right
  rw [B.connect_eq z h le_rfl g r]
  obtain ⟨p,ip,ep⟩ := B.proj_exists h g w
  have e : p ≫ B.inc h g ≫ B.proj z r = B.proj z r := by
    apply B.proj_ext h g w
    · rw [← assoc,ip,id_comp]
    · rw [← assoc,ep,zero_comp,B.eval_proj]
  have e' : B.proj z r ≫ B.inc (z.le_top a) r ≫ p = p := by
    apply B.proj_ext (z.le_top a) r (z.cap a)
    · rw [← assoc,B.inc_proj,id_comp]
    · rw [← assoc,B.eval_proj,zero_comp,ep]
  change IsIso (B.inc h g ≫ B.proj z r)
  exact ⟨B.inc (z.le_top a) r ≫ p, by rw [assoc,e',ip], by rw [assoc,e,B.inc_proj]⟩

/-! ## Assembly -/

@[reducible] def obj : Arc P → C
  | sec b => V.obj b
  | slot _ _ h => B.S h
  | obs a => B.obsObj z a

def arrow : ∀ {x y : Arc P}, x ≤ y → (B.obj z x ⟶ B.obj z y)
  | sec _ , sec _, h => V.go h
  | sec _ , slot _ _ k, h => V.go h ≫ B.eval k
  | sec _ , obs _, _ => 0
  | slot _ _ k, slot _ _ l, h => B.map k l h.1 h.2
  | slot _ _ k, obs _, h => B.connect z k h
  | obs a, obs _, h => B.connect z (z.le_top a) h
  | slot .., sec .., h => False.elim h
  | obs .., sec .., h => False.elim h
  | obs .., slot .., h => False.elim h

theorem arrow_comp {x y v : Arc P} (h : x ≤ y) (k : y ≤ v) :
    B.arrow z h ≫ B.arrow z k = B.arrow z (h.trans k) := by
  cases x <;> cases y <;> cases v
  all_goals try exact False.elim h
  all_goals try exact False.elim k
  all_goals simp [arrow, obj, eval_map, map_connect, eval_connect, connect_connect]

def ext : Arc P ⥤ C where
  obj := B.obj z
  map f := B.arrow z f.le
  map_id x := by cases x <;> simp [arrow, obj, connect_cap]
  map_comp _ _ := (B.arrow_comp ..).symm

theorem arced : Arced o (B.ext z) where
  null _ _ := rfl
  slot_zero := B.slot_zero
  excision := B.excision
  crit_eval h w := by
    change IsIso (V.go le_rfl ≫ B.eval h)
    rw [V.go_refl,id_comp]
    exact B.crit_eval h w
  crit_conn := B.crit_connect z
  ses_slot := B.slot_ses

/-- Calibration from the normalization of shifted readings. -/
theorem calibrated (H : Cal B z) : Calibrated z (B.ext z) where
  slot_eq h := by
    obtain ⟨e,k⟩ := H h
    let R := z.atSlot h
    refine ⟨e.symm,?_⟩
    change B.map h R.fromSlot.cd R.fromSlot.ac R.fromSlot.bd =
      eqToHom e.symm ≫ V.go R.fromRep.bd ≫ B.eval R.fromSlot.cd
    rw [← cancel_epi (eqToHom e), eqToHom_trans_assoc,eqToHom_refl,id_comp,
      ← k,assoc,B.read_map R.fromSlot (Tile.refl R.fromSlot.cd)
        R.fromSlot.ac R.fromSlot.bd le_rfl le_rfl]
    simp [eval]
  obs_eq a := ⟨rfl,B.connect_cap z a⟩

end Book

public theorem exists_arced (H : Binary o V) (z : Zoom P o) :
    ∃ F : Arc P ⥤ C, Arced o F ∧ Calibrated z F ∧ secs P ⋙ F = V := by
  obtain ⟨B,h⟩ := book H z
  exact ⟨B.ext z,B.arced z,B.calibrated z h,rfl⟩

end BSD.P2.Rect.ProlongProof

end OAI.NumberTheory.BirchSwinnertonDyer
