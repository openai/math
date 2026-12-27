module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace

/-!
Package the compatible solutions and graded cell readings.
-/

@[expose] public noncomputable section

/-!
### Keys and prices
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m s s' : Finset ℝ} {z w : Tile Y} {i : ℝ}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}
variable {x y : a.E s}

/-- Leaf factor in the group mass product.
A positive-layer leaf has its increment factor.
Among layer-zero leaves only the marked ones use their increment; the
others are free and cost 1. (A packed leaf always has positive layer.) -/
def slip (m : Finset ℝ) (i : ℝ) (u : Stamp Y) : ℝ :=
  if u.lev = 0 ∧ i ∉ m then 1 else u.mass / Y.b

/-- Product charge of the key. -/
def mass (m : Finset ℝ) (A : Pack Y) (z : Tile Y) : ℝ :=
  ∏ i ∈ Y.V.erase A.r, slip m i (z i)

/-- List of group keys, for a whole cell or its overlap.
Only used on legal stages, where this set really is finite. -/
def keys (m : Finset ℝ) (k : Dial Y) (A : Pack Y) (o : Bool) : Finset (Tile Y) :=
  by classical
     exact if h : {z | Key k o A z ∧ Basic m A z}.Finite then h.toFinset else ∅

def rack (a : Arena C (Y.fielding f)) : Rack (Pack Y) (Dial Y) (Tile Y) where
  keys m k A := keys m k A false
  core := spine
  weight m _ A z := a.volume * (Y.start f * f) * mass m A z

lemma slip_nn {u : Stamp Y} : 0 ≤ slip m i u := by
  unfold slip
  split
  · exact zero_le_one
  · exact div_nonneg u.mass_nonneg Y.b_pos.le

lemma mass_nn : 0 ≤ mass m A z :=
  Finset.prod_nonneg fun _ _ => slip_nn

lemma keys_mem (g : k.Good f) : z ∈ keys m k A o ↔ Key k o A z ∧ Basic m A z := by
  have fin : {z | Key k o A z ∧ Basic m A z}.Finite :=
    (keys_finite g).subset fun _ h => h.1
  rw [keys, _root_.dite_eq_left fin, fin.mem_toFinset]
  rfl

lemma keys_overlap (g : k.Good f) : keys m k A true ⊆ keys m k A false := by
  intro _ hz
  obtain ⟨h, b⟩ := (keys_mem g).mp hz
  exact (keys_mem g).mpr ⟨⟨h.play, by simp⟩, b⟩

lemma keys_on (g : k.Good f) (ms : m ⊆ s) (v : s ⊆ Y.V) :
    z ∈ keys m k A o ∧ spine m A z ⊆ s ↔ On k s o A z ∧ Basic m A z := by
  rw [keys_mem g]
  exact ⟨fun ⟨⟨h, b⟩, sp⟩ => ⟨h.on_basic b sp v, b⟩,
    fun ⟨h, b⟩ => ⟨⟨h.toKey, b⟩, h.spine_sub ms⟩⟩

lemma mass_last :
    (Y.last.window A.d).mass = Y.b := by
  rw [Stamp.window, Y.mass_sum_leaf, Y.mass_last]

lemma gap (A : Pack Y) (u : Stamp Y) :
    (u.window A.d).mass - (u.offset A.d).mass = u.mass := by
  rw [Stamp.window_eq, Window.mass_add, u.mass_leaf, add_sub_cancel_left]

lemma hole_free (b : Basic m A z) (hi : i ∈ Y.V) (n : i ∉ spine m A z) :
    offset m A z i = 0 ∧ ((z i).window A.d).mass = Y.b := by
  have h := Finset.mem_sdiff.mpr ⟨hi, n⟩
  rw [b i n]
  exact ⟨_root_.ite_eq_left h, mass_last⟩

lemma packed_positive (g : k.Good f) (h : Key k o A z) (hi : i ∈ Y.V.erase A.r)
    (p : i ∈ A.U) : (z i).lev ≠ 0 :=
  (h.play.packed_pos g (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, p⟩)).ne'

lemma optional (g : k.Good f) (h : Key k o A z) (hi : i ∈ Y.V.erase A.r) :
    (z i).lev = 0 ∧ i ∉ m ↔ i ∉ spine m A z := by
  have pay := packed_positive g h hi
  have := (Finset.mem_erase.mp hi).2
  rw [mem_spine]
  tauto

lemma On.price_eq (g : k.Good f) (h : On k s o A z) (b : Basic m A z)
    (ms : m ⊆ s) :
    (∏ i ∈ (z.slot A s).leaves,
      (((z.slot A s).w i).mass - (offset m A z i).mass) / Y.b) = mass m A z := by
  unfold mass
  refine Finset.prod_subset_one_on_sdiff (fun _ => h.leaf) ?_ ?_
  · intro i hi
    obtain ⟨v, n⟩ := Finset.mem_sdiff.mp hi
    have ns : i ∉ s := fun r => n (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp v).1, r⟩)
    exact _root_.ite_eq_left ((optional g h.toKey v).mpr (fun r => ns (h.spine_sub ms r)))
  · intro i hi
    have v := h.leaf hi
    change (((z i).window A.d).mass - _) / _ = _
    simp only [slip, optional g h.toKey v]
    split
    · rename_i n
      obtain ⟨oz, mw⟩ := hole_free b (Finset.mem_erase.mp v).2 n
      simp [oz, mw, Y.b_pos.ne']
    · rename_i sp
      have nh : i ∉ holes m A z := fun r => sp (Finset.mem_sdiff.mp r).2
      rw [offset, Tile.offsets, _root_.ite_eq_right nh, gap]

lemma On.layer (g : k.Good f) (h : On k s o A z) :
    (Y.fielding f).Layer (z.slot A s) (offset m A z) (z.depth A (k A) f) :=
  h.layer' g

lemma On.paid_depth (g : k.OK f m) (paid : (Y.kit f).paid m k) (h : On k s o A z) :
    ∃ d : ℝ, z.depth A (k A) f = ↑d ∧ d ≤ Y.start f := by
  have m := Dial.paid_measured g paid
  refine ⟨_, z.depth_price A m, (h.play.price_bounds g.toGood m).2.trans ?_⟩
  exact (Knob.base_bounds A (zero_le_one.trans (Y.start_one g.fee))).2

/-- Cost at any core-supporting face fits in the weight. -/
lemma On.price (g : k.OK f m) (paid : (Y.kit f).paid m k) (h : On k s o A z)
    (b : Basic m A z) (ms : m ⊆ s) :
    FinLen (a.K (z.slot A s) (offset m A z) (z.depth A (k A) f)) ∧
    flen (a.K (z.slot A s) (offset m A z) (z.depth A (k A) f)) ≤ (rack a).weight m k A z := by
  obtain ⟨d, eq, le⟩ := h.paid_depth g paid
  have layer := h.layer (m := m) g.toGood
  rw [eq] at layer ⊢
  obtain ⟨fin, cost⟩ := a.cost layer
  refine ⟨fin, cost.trans ?_⟩
  change a.volume * (d * f) * (∏ i ∈ _, (_ - _) / Y.b) ≤
    a.volume * (Y.start f * f) * mass m A z
  rw [h.price_eq g.toGood b ms]
  have hv := a.basic.volume_pos
  have hf : 0 ≤ f := zero_le_one.trans a.basic.one_fee
  have nn : 0 ≤ mass m A z := mass_nn
  gcongr

end Echo
end BSD.P3.Pocket

/-!
### Furnace
-/

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m : Finset ℝ} {z w : Tile Y} {i : ℝ}
variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}
variable {s t : Faces Y.V} {x y : a.E s.val}

variable (a)

def ambient : Faces Y.V ⥤ C :=
  (show Monotone (fun t : Faces Y.V => t.val) from fun _ _ h => h).functor ⋙ a.F

/-- Graded-piece test at a key and face. -/
def test (m : Finset ℝ) (k : Dial Y) (A : Pack Y) (s : Faces Y.V) (z : Tile Y) :
    Tooth C (a.E s.val) where
  live := spine m A z ⊆ s.val
  Q := a.Q (z.slot A s.val) (z.depth A (k A) f)
  K := a.K (z.slot A s.val) (offset m A z) (z.depth A (k A) f)
  ι := (a.inc ..).arrow
  peek := a.read (z.slot A s.val) (z.depth A (k A) f)

def tape (m : Finset ℝ) (k : Dial Y) (A : Pack Y) (s : Faces Y.V) :
    Ribbon C (a.E s.val) (Tile Y) :=
  ⟨test a m k A s⟩

def diagonal (s : Finset ℝ) : a.E s →ₗ[R C] Band a where
  toFun := broadcast
  map_add' x y := by
    funext t B
    by_cases h : s ⊆ t <;> simp [broadcast, h]
  map_smul' c x := by
    funext t B
    by_cases h : s ⊆ t <;> simp [broadcast, h]

/-- Data brought to the categorification step. -/
def furnace : Furnace (ambient a) (Band a) (Y.kit f) (rack a) where
  pack A := A.U
  veil k A s o := blank a k s.val o A
  sol k s := solution a k s.val
  atCell A s :=
    { toFun := fun u => u s.val A
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  diag s := diagonal a s.val
  inner m k A := keys m k A true
  tape := tape a
  grow m k A {s t} _ z :=
    a.raise (z.slot A Y.V) (offset m A z) (z.depth A (k A) f) s.val t.val

lemma labels : (furnace a).labels m k A o = keys m k A o := by cases o <;> rfl

variable {a}

variable (g : k.OK f m)
include g

lemma prior_iff (ms : m ⊆ s.val) :
    (tape a m k A s).Prior (keys m k A o) z x ↔ EarlierZero a k m s.val o A z x := by
  constructor
  · intro h w hw b lt
    obtain ⟨mem, live⟩ := (keys_on g.toGood ms s.property.1).mpr ⟨hw, b⟩
    exact h w mem lt live
  · intro h w mem lt live
    obtain ⟨hw, b⟩ := (keys_on g.toGood ms s.property.1).mp ⟨mem, live⟩
    exact h w hw b lt

/-- Each graded test realizes exactly the simultaneous kernel. -/
lemma tape_ready (ms : m ⊆ s.val) :
    (tape a m k A s).Ready (keys m k A o) := by
  intro z mem live
  obtain ⟨h, b⟩ := (keys_on g.toGood ms s.property.1).mp ⟨mem, live⟩
  have layer := h.layer (m := m) g.toGood
  let T := z.slot A s.val
  let d := z.depth A (k A) f
  let sub := a.inc T (offset m A z) d
  exact {
    mono := inferInstanceAs (Mono sub.arrow)
    in_piece x pr :=
      (a.clear_iff layer).mp
        (earlier_dies g.toGood g.carries ms h b ((prior_iff g ms).mp pr))
    onto y := by
      obtain ⟨u, r⟩ := a.surj layer.toOk (ap sub.arrow y)
      obtain ⟨x, hx, pr⟩ := dies_represented g.toGood h b <|
        (a.clear_iff layer).mpr (r.symm ▸ arrow_mem sub y)
      change a.E T.face at u x
      change a.read T d (u-x) = 0 at hx
      rw [map_sub, sub_eq_zero] at hx
      exact ⟨x, (prior_iff g ms).mpr pr, hx.symm.trans r⟩
  }

lemma tape_blank (ms : m ⊆ s.val) :
    (tape a m k A s).Blank (keys m k A o) x ↔ x ∈ blank a k s.val o A := by
  rw [blank_basic g.toGood g.carries ms]
  constructor
  · intro h w hw b
    obtain ⟨mem, live⟩ := (keys_on g.toGood ms s.property.1).mpr ⟨hw, b⟩
    exact h w mem live
  · intro h w mem live
    obtain ⟨hw, b⟩ := (keys_on g.toGood ms s.property.1).mp ⟨mem, live⟩
    exact h w hw b

/-- Adding outsiders preserves grading and acts by the slot maps. -/
lemma tape_rises (e : s ⟶ t) (ms : m ⊆ s.val) (pa : A.U ⊆ s.val) :
    (tape a m k A s).Rises (keys m k A o) (tape a m k A t)
      (a.via (leOfHom e)) ((furnace a).grow m k A e) := by
  have st : s.val ⊆ t.val := leOfHom e
  intro z mem live
  obtain ⟨h, b⟩ := (keys_on g.toGood (ms.trans st) t.property.1).mp ⟨mem, live⟩
  constructor
  · intro not_live x pr
    refine basic_zero_via g.toGood g.carries ms pa st h b ?_
    intro w hw bw le
    rcases le.eq_or_lt with rfl | lt
    · exact (not_live (hw.spine_sub ms)).elim
    · exact (prior_iff g ms).mp pr w hw bw lt
  · intro sp x _ y eq
    have layer := h.layer (m := m) g.toGood
    let T := z.slot A Y.V
    let d := z.depth A (k A) f
    let low := offset m A z
    have play := a.outside (T := T) layer st (pa A.mem)
      (fun _ hi n => (hole_free b (t.property.1 hi)
        (fun r => n ((show _ ⊆ s.val from sp) r))).1)
      le_rfl
    change ap (a.inc (T.on s.val) low d).arrow y = a.read (T.on s.val) d x at eq
    change ap (a.inc (T.on t.val) low d).arrow
      (ap (a.rk low (T.on s.val) d (T.on t.val) d) y) = _
    rw [← ap_comp, play.rk, ap_comp, eq, play.toHeard.read]
    rfl

lemma two_free (hz : z ∈ keys m k A false) :
    TwoFree (V := Y.V) (spine m A z)
      (fun s => (test a m k A s z).K)
      (fun f => (furnace a).grow m k A f z) := by
  intro i j ne s t u w sp ni nj ht hu hw a₁ a₂ a₃ a₄
  obtain ⟨key, b⟩ := (keys_mem g.toGood).mp hz
  have sub : s.val ⊆ w.val := leOfHom (a₁ ≫ a₃)
  have on := key.on_basic b (sp.trans sub) w.property.1
  have iv : i ∈ Y.V := t.property.1 (ht.symm ▸ Finset.mem_insert_self ..)
  have jv : j ∈ Y.V := u.property.1 (hu.symm ▸ Finset.mem_insert_self ..)
  obtain ⟨oi, ci⟩ := hole_free b iv (fun r => ni (sp r))
  obtain ⟨oj, cj⟩ := hole_free b jv (fun r => nj (sp r))
  obtain ⟨sq, sq'⟩ := a.pair_on (T := z.slot A Y.V) (on.layer g.toGood) (z.short _ _)
    (sp (packed_spine A.mem)) ni nj ne ht hu (hw.trans (congrArg (insert i) hu)) oi oj ci cj
  exact ⟨sq, sq'.isColimit'⟩

lemma grade : (furnace a).Grade m k A where
  inner_subset := keys_overlap g.toGood
  cores _ _ := spine_world g.sub
  mandatory _ _ := ⟨⟨_, packed_spine A.mem⟩, mark_spine, packed_spine⟩
  live _ _ _ := Iff.rfl
  ready _ ms _ := by rw [labels]; exact tape_ready g ms
  blank _ ms _ _ := by rw [labels]; exact tape_blank g ms
  grows e ms pa _ := by rw [labels]; exact tape_rises g e ms pa
  two _ := two_free g
  cost paid _ hz s sp :=
    let ⟨key, b⟩ := (keys_mem g.toGood).mp hz
    (key.on_basic b sp s.property.1).price g paid b (mark_spine.trans sp)

open CategoryTheory.Limits
variable [limits : HasLimitsOfSize.{0,0} C] [exactLim : AB5StarOfSize.{0,0} C]
  [pres : PreservesLimitsOfSize.{0,0} (FM.embedding C)]
omit limits exactLim pres

include limits exactLim pres in
lemma solves (ms : m ⊆ s.val) : (furnace a).Solves k s := by
  have q : k.Show s.val := g.onFace ms s.property.1 s.property.2
  exact {
    upward _ le := solution_up le
    outside {t} e _ hx _ p := sub_mem_comm_iff.mp
      (((mem_solution.mp hx).sends _ _ (by rfl) (leOfHom e) t.property.1).outside g.toGood p)
    transfers t le _ hx :=
      ((mem_solution.mp hx).sends _ _ (by rfl) le t.property.1).descends g.toGood q t.property.1
    ancestor _ _ hx :=
      ((mem_solution.mp hx).good _ (by rfl) s.property.1).ancestor g.toGood q
    onto A y hy :=
      let ⟨x, hx, eq, pr⟩ := realize g.toGood q hy
      ⟨x, hx, fun B lt => show x s.val B ∈ _ from pr B lt ▸ zero_mem _,
       sub_mem_comm_iff.mp eq⟩
    diag_mem := broadcast_mem
  }

omit g

lemma on_same (same : (k A).Same (k' A))
    (hill : o = true → (k A).h = (k' A).h) {s : Finset ℝ} :
    On k s o A z ↔ On k' s o A z :=
  ⟨fun h =>
    ⟨⟨(Tile.play_same same).mp h.play, fun e => (h.shade e).up (hill e).ge⟩,
     h.face, h.packed, h.off⟩,
   fun h =>
    ⟨⟨(Tile.play_same same).mpr h.play, fun e => (h.shade e).up (hill e).le⟩,
     h.face, h.packed, h.off⟩⟩

lemma blank_eq (same : (k A).Same (k' A))
    (hill : o = true → (k A).h = (k' A).h) (dep : (k A).Z = (k' A).Z)
    (s : Finset ℝ) :
    blank a k' s o A = blank a k s o A := by
  have key z : cut a k s A z = cut a k' s A z := by
    have eq : z.depth A (k A) f = z.depth A (k' A) f := by simp only [Tile.depth, Knob.pay, dep]
    rw [cut, cut, eq]
  simp only [blank, on_same same hill, key]

include g

lemma move (g' : k'.OK f m) (le : k ≤ k') : (furnace a).Move k k' s where
  sol_le := solution_mono le
  veil_le _ _ := blank_mono g.toGood g'.toGood le
  other _ step B ne _ := by
    have eq : k B = k' B := step.elim
      (fun p => Dial.Easy.fixed p B ne)
      (fun p => Dial.Hard.fixed p B ne)
    exact blank_eq (by rw [eq]; exact ⟨rfl, rfl, rfl⟩) (fun _ => by rw [eq]) (by rw [eq]) _
  easy _ step _ h :=
    let ⟨y, p, q⟩ := lift_blank g.toGood g'.toGood (Dial.Easy.h step).symm h
    ⟨y, p, sub_mem_comm_iff.mp q⟩
  hard _ step := blank_eq (Dial.Hard.same step) (by simp) (Dial.Hard.Z step) _

lemma asleep (h : (Y.kit f).asleep m k) :
    blank a k s.val false A = ⊤ := by
  obtain ⟨i, hi, p⟩ := h
  refine top_unique (fun _ _ => mem_blank.mpr fun _ h => ?_)
  exfalso
  have w := h.play.T_pos g.toGood (g.sub hi)
  rw [p] at w
  norm_num at w

end Echo
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
