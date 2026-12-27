module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rect

/-- Isolated incidence data of an additive family on frequency intervals.
Used to form direct sums uniformly for stars and for paired lanes. -/
structure Panel (C : Type*) [Category C] [Preadditive C] where
  K : Slab → C
  proj {I J : Slab} (h : I ≤ J) : K I ⟶ K J
  pad {I J : Slab} (h : I ≤ J) : K J ⟶ K I
  empty {I : Slab} (h : I.hi ≤ I.lo) : IsZero (K I)
  proj_id (I) : proj (le_refl I) = 𝟙 _
  proj_proj {I J L} (h : I ≤ J) (k : J ≤ L) : proj h ≫ proj k = proj (h.trans k)
  pad_pad {I J L} (h : J ≤ L) (k : I ≤ J) : pad h ≫ pad k = pad (k.trans h)
  pad_proj {I J} (h : I ≤ J) : pad h ≫ proj h = 𝟙 _
  diamond {I J L N} (h : I ≤ J) (k : I ≤ L) (u : J ≤ N) (v : L ≤ N)
    (e : N = J ⊔ L) : pad h ≫ proj k = proj u ≫ pad v
  halves (I : Slab) (c : ℝ) :
    proj (I.le_left c) ≫ pad (I.le_left c) + proj (I.le_right c) ≫ pad (I.le_right c) = 𝟙 _

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]

@[instance_reducible]
def SightLaw.panel {p : Cfg} {X : Sight p C} (h : SightLaw X) (s : p.Plays) : Panel C where
  K := X.step s
  proj := X.proj s
  pad := h.pad s
  empty := h.step_empty s _
  proj_id := h.proj_id s
  proj_proj := h.proj_proj s
  pad_pad := h.pad_pad s
  pad_proj := h.pad_proj s
  diamond := h.pad_proj_inter s
  halves I c := by
    have e : (I.left c).hi ≤ (I.right c).lo :=
      (min_le_right ..).trans (le_max_right ..)
    apply (h.step_split s I c).joint
    · rw [add_comp,assoc,assoc,h.pad_proj,h.pad_proj_off s _ _ (.inl e),
        comp_zero,add_zero,comp_id,id_comp]
    · rw [add_comp,assoc,assoc,h.pad_proj,h.pad_proj_off s _ _ (.inr e),
        comp_zero,zero_add,comp_id,id_comp]

namespace Panel

attribute [reassoc] proj_proj pad_pad pad_proj diamond

variable (P : Panel C)

@[instance_reducible]
def post (F : C ⥤ D) [F.Additive] : Panel D where
  K I := F.obj (P.K I)
  proj h := F.map (P.proj h)
  pad h := F.map (P.pad h)
  empty h := F.map_isZero (P.empty h)
  proj_id I := by simp [P.proj_id]
  proj_proj h k := by rw [← F.map_comp,P.proj_proj]
  pad_pad h k := by rw [← F.map_comp,P.pad_pad]
  pad_proj h := by rw [← F.map_comp,P.pad_proj,F.map_id]
  diamond h k u v e := by rw [← F.map_comp,P.diamond h k u v e,F.map_comp]
  halves I c := by simpa using congrArg F.map (P.halves I c)

/-- Passage via the intersection. -/
def move (I J : Slab) : P.K I ⟶ P.K J :=
  P.proj (le_sup_left (b := J)) ≫ P.pad le_sup_right

variable {I J K' L : Slab}

@[reassoc]
lemma pad_proj_move (h : I ≤ J) (k : I ≤ L) :
    P.pad h ≫ P.proj k = P.move J L := P.diamond _ _ _ _ rfl

@[reassoc] lemma pad_id (I) : P.pad (le_refl I) = 𝟙 _ := by
  simpa [P.proj_id] using P.pad_proj (le_refl I)

@[reassoc] lemma move_proj (i) (h : I ≤ J) :
    P.move i I ≫ P.proj h = P.move i J := by
  rw [← P.pad_proj_move inf_le_left inf_le_right,assoc,P.proj_proj,P.pad_proj_move]

@[reassoc] lemma pad_move (h : I ≤ J) (i) :
    P.pad h ≫ P.move I i = P.move J i := by
  rw [← P.pad_proj_move inf_le_left inf_le_right,P.pad_pad_assoc,P.pad_proj_move]

@[reassoc] lemma move_self (I) : P.move I I = 𝟙 _ := by
  rw [← P.pad_proj_move le_rfl le_rfl,P.pad_proj]

@[reassoc] lemma move_down (h : I ≤ J) : P.move I J = P.proj h := by
  rw [← P.move_proj I h,P.move_self,id_comp]

@[reassoc] lemma move_up (h : I ≤ J) : P.move J I = P.pad h := by
  rw [← P.pad_move h I,P.move_self,comp_id]


@[reassoc]
lemma move_zero (h : I.hi ≤ J.lo ∨ J.hi ≤ I.lo) : P.move I J = 0 := by
  have h' : (I ⊔ J).hi ≤ (I ⊔ J).lo :=
    h.elim (fun g => min_le_of_left_le (le_max_of_le_right g))
      (fun g => min_le_of_right_le (le_max_of_le_left g))
  rw [move,(P.empty h').eq_of_src (P.pad _) 0,comp_zero]

lemma joint {T} (x y : T ⟶ P.K I) (c : ℝ)
    (l : x ≫ P.proj (I.le_left c) = y ≫ P.proj (I.le_left c))
    (r : x ≫ P.proj (I.le_right c) = y ≫ P.proj (I.le_right c)) : x = y := by
  rw [← comp_id x,← comp_id y,← P.halves I c,comp_add,comp_add,reassoc_of% l,reassoc_of% r]

/-- A row-compatible reading from all slabs above `a`. -/
structure Packet (a : ℝ) (T : C) where
  row {I : Slab} (h : a ≤ I.lo) : T ⟶ P.K I
  narrow {I J : Slab} (h : a ≤ I.lo) (ij : I ≤ J) :
    row h ≫ P.proj ij = row (h.trans ij.1)

def singleton (a) (I) : P.Packet a (P.K I) where
  row {J} _ := P.move I J
  narrow _ _ := P.move_proj ..

namespace Packet

attribute [reassoc] narrow

variable {P} {a b c : ℝ} {T T' : C} (m : P.Packet a T)

@[simps]
def pre (z : T' ⟶ T) : P.Packet a T' where
  row h := z ≫ m.row h
  narrow _ _ := by rw [assoc,narrow]

@[simps]
def later (ab : a ≤ b) : P.Packet b T where
  row h := m.row (ab.trans h)
  narrow _ _ := m.narrow ..

/-- Vanishes beyond deadline `b`. -/
def Below (b : ℝ) : Prop := ∀ {I : Slab} (h : a ≤ I.lo), b ≤ I.lo → m.row h = 0

def Finite : Prop := ∃ b, m.Below b

variable {m}

lemma Below.pre (u : m.Below b) (f : T' ⟶ T) : (m.pre f).Below b :=
  fun {_} _ h => by simp only [pre_row,u _ h,comp_zero]

lemma Finite.pre (u : m.Finite) (f : T' ⟶ T) : (m.pre f).Finite :=
  ⟨_,Below.pre u.choose_spec f⟩

lemma Finite.later (u : m.Finite) (ab : a ≤ b) : (m.later ab).Finite :=
  ⟨_,fun {_} _ => u.choose_spec _⟩

lemma finite_singleton : (P.singleton a I).Finite :=
  ⟨I.hi,fun _ h => P.move_zero (.inl h)⟩

/-- Packet consisting of one column followed by a compatible move. -/
@[reassoc]
lemma Below.one (u : m.Below b) (h : a ≤ I.lo) :
    m.row (I := ⟨a,b⟩) le_rfl ≫ P.move _ I = m.row h := by
  apply P.joint _ _ b
  · have k : (⟨a,b⟩ : Slab) ≤ I.left b := ⟨h,min_le_right ..⟩
    rw [assoc,P.move_proj,P.move_down k,narrow,narrow]
  · rw [assoc,P.move_proj,P.move_zero (.inl (le_max_right ..)),comp_zero,
      narrow,u _ (le_max_right ..)]

variable (m)

/-- Extend to a different starting point, using zero-padding if needed. -/
def grow (d : ℝ) : P.Packet d T where
  row {I} _ :=
    m.row (I := I.right a) (le_max_right ..) ≫ P.pad (I.le_right _)
  narrow {I J} _ ij := by
    have k : I.right a ≤ J.right a := ⟨max_le_max ij.1 le_rfl, ij.2⟩
    rw [assoc,P.diamond _ _ k (J.le_right _) ?_,narrow_assoc]
    ext
    · simp only [Slab.sup_lo,Slab.right_lo]
      rw [max_assoc,max_comm a,← max_assoc,max_eq_right ij.1]
    · simp [min_eq_right ij.2]

@[reassoc]
lemma grow_same (h : b ≤ I.lo) (k : a ≤ I.lo) : (m.grow b).row h = m.row k := by
  have e : I.right a ≤ I := ⟨max_le le_rfl k,le_rfl⟩
  change m.row _ ≫ P.pad _ = _
  rw [← P.move_up,P.move_down e,m.narrow]

@[reassoc]
lemma grow_zero (h : b ≤ I.lo) (k : I.hi ≤ a) : (m.grow b).row h = 0 := by
  change m.row _ ≫ P.pad _ = _
  have z : (I.right a).hi ≤ (I.right a).lo := k.trans (le_max_right ..)
  rw [(P.empty z).eq_of_tgt (m.row _) 0,zero_comp]

def post (F : C ⥤ D) [F.Additive] : (P.post F).Packet a (F.obj T) where
  row h := F.map (m.row h)
  narrow _ _ := ((F.map_comp ..).symm.trans (congrArg F.map (m.narrow ..)))

end Packet

/-- A model of tails in which individual slab readings detect maps. -/
structure Roll where
  obj : ℝ → C
  packet (a) : P.Packet a (obj a)
  put (a : ℝ) (I : Slab) : P.K I ⟶ obj a
  jump (a b) : obj a ⟶ obj b
  detect {T} {a} {f g : T ⟶ obj a} : (∀ {I : Slab} (h : a ≤ I.lo),
    f ≫ (packet a).row h = g ≫ (packet a).row h) → f = g
  read_put (a I) {J : Slab} (h : a ≤ J.lo) :
    put a I ≫ (packet a).row h = P.move I J
  read_jump (a b) {I : Slab} (h : b ≤ I.lo) :
    jump a b ≫ (packet b).row h = ((packet a).grow b).row h

namespace Roll
variable {P} (S : P.Roll) {a b c : ℝ}

abbrev get {a : ℝ} {I : Slab} (h : a ≤ I.lo) := (S.packet a).row h

lemma ext {T} {f g : T ⟶ S.obj a}
    (h : ∀ {I : Slab} (h : a ≤ I.lo), f ≫ S.get h = g ≫ S.get h) : f = g := S.detect h

@[reassoc]
lemma get_proj (h : a ≤ I.lo) (ij : I ≤ J) :
    S.get h ≫ P.proj ij = S.get (h.trans ij.1) := (S.packet a).narrow ..

@[reassoc]
lemma put_get (i) (h : a ≤ J.lo) :
    S.put a i ≫ S.get h = P.move i J := S.read_put ..

@[reassoc]
lemma put_get_id (h : a ≤ I.lo) : S.put a I ≫ S.get h = 𝟙 _ := by
  rw [put_get,P.move_self]

@[reassoc]
lemma pad_put (ij : I ≤ J) (a) :
    P.pad ij ≫ S.put a I = S.put a J := S.ext (by
      intro L h; rw [assoc, put_get, P.pad_move, put_get])

@[reassoc]
lemma jump_get (h : b ≤ I.lo) (k : a ≤ I.lo) :
    S.jump a b ≫ S.get h = S.get k :=
  (S.read_jump ..).trans (Packet.grow_same _ h k)

@[reassoc]
lemma jump_get_zero (h : b ≤ I.lo) (k : I.hi ≤ a) :
    S.jump a b ≫ S.get h = 0 :=
  (S.read_jump ..).trans (Packet.grow_zero _ h k)

abbrev toss (_ab : a ≤ b) := S.jump a b

@[reassoc]
lemma toss_get (ab : a ≤ b) (h : b ≤ I.lo) :
    S.toss ab ≫ S.get h = S.get (ab.trans h) := S.jump_get h _

@[reassoc]
lemma jump_self (a) : S.jump a a = 𝟙 _ := S.ext (by
  intro I h; rw [jump_get _ h h,id_comp])

@[reassoc]
lemma jump_toss (a) (bc : b ≤ c) : S.jump a b ≫ S.toss bc = S.jump a c := S.ext (by
  intro I h; rw [assoc,toss_get]; exact (S.read_jump ..).trans (S.read_jump a c h).symm)

@[reassoc]
lemma put_toss (i) (ab : a ≤ b) : S.put a i ≫ S.toss ab = S.put b i := S.ext (by
  intro I h; rw [assoc,toss_get,put_get,put_get])

lemma cut_ext {T} {f g : T ⟶ S.obj a} (c : ℝ)
    (lo : ∀ {I : Slab} (h : a ≤ I.lo), I.hi ≤ c → f ≫ S.get h = g ≫ S.get h)
    (hi : ∀ {I : Slab} (h : a ≤ I.lo), c ≤ I.lo → f ≫ S.get h = g ≫ S.get h) :
    f = g := S.ext (by
  intro I h
  refine P.joint _ _ c ?_ ?_
  · rw [assoc,assoc,get_proj,lo _ (min_le_right ..)]
  · rw [assoc,assoc,get_proj,hi _ (le_max_right ..)])

@[reassoc]
lemma jump_jump (ab : a ≤ b) (x) :
    S.jump b a ≫ S.jump a x = S.jump b x :=
  S.cut_ext a
    (by intro I h k; rw [assoc,S.jump_get_zero h k, comp_zero,S.jump_get_zero h (k.trans ab)])
    (by intro I h k; rw [assoc,S.jump_get h k];
        exact (S.read_jump ..).trans (S.read_jump b x h).symm)

@[reassoc]
lemma put_jump (k : a ≤ I.lo) (b) :
    S.put a I ≫ S.jump a b = S.put b I :=
  S.cut_ext a
    (by intro J h e; rw [assoc,S.jump_get_zero h e,comp_zero,put_get,P.move_zero (.inr (e.trans k))])
    (by intro J h e; rw [assoc,S.jump_get h e,put_get,put_get])

@[reassoc]
lemma put_zero (h : I.hi ≤ a) : S.put a I = 0 := S.ext (by
  intro J k; rw [put_get, P.move_zero (.inl (h.trans k)), zero_comp])

abbrev tip (a b) : S.obj a ⟶ P.K ⟨a,b⟩ := S.get le_rfl

lemma total (ab : a ≤ b) :
    S.tip a b ≫ S.put a _ + S.toss ab ≫ S.jump b a = 𝟙 _ := by
  apply S.cut_ext b
  · intro I h k
    have e : (⟨a,b⟩ : Slab) ≤ I := ⟨h,k⟩
    rw [add_comp,assoc,assoc,S.jump_get_zero h k,comp_zero,add_zero,
        put_get,P.move_down e,tip,get_proj,id_comp]
  · intro I h k
    rw [add_comp,assoc,assoc,put_get,P.move_zero (.inl k),comp_zero,zero_add,
      S.jump_get h k,toss_get,id_comp]

@[instance_reducible]
def split (ab : a ≤ b) : BinSum (P.K ⟨a,b⟩) (S.obj b) where
  pt := S.obj a
  fst := S.tip a b
  snd := S.toss ab
  inl := S.put a _
  inr := S.jump b a
  inl_fst := S.put_get_id _
  inl_snd := by rw [S.put_toss,S.put_zero (by exact le_refl b)]
  inr_fst := S.jump_get_zero _ le_rfl
  inr_snd := by rw [jump_toss,jump_self]
  total := S.total ab

end Roll
end Panel
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
