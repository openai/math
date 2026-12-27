module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Stamp

/-!
# Cadence: a product of loops in Tone as a stamp
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Coupon
open Paint Aces

variable {n : ℕ}

variable {X : QP ℚ} (q : Fin n → Tune X)

theorem lit_of {v w : Tri n} (h : v ≤ w) (hw : (tag X w).lit) : (tag X v).lit :=
  Set.subset_empty_iff.mp ((script_mono h).trans (le_of_eq hw))

def beatMap {v w : Tri n} (h : v ≤ w) :
    tag X v ⟶ tag X w where
  val := (tag X w).bit * (phrase q v w).val
  alg x := (𝟙 (tag X w) : _ ⟶ _).alg x |>.mul ((phrase q v w).alg x)
  lights := by
    intro x hx
    obtain hw := ((𝟙 (tag X w) : _ ⟶ _).lights (left_ne_zero_of_mul hx)).2
    exact ⟨lit_of h hw, hw⟩

def clavier : Tri n ⥤ Tone X where
  obj := tag X
  map f := beatMap q f.le
  map_id _ := Tone.hom_ext (by simp [beatMap])
  map_comp {u v w} a b := Tone.hom_ext (by
    simp only [beatMap, Tone.comp_val]
    rw [←phrase_mul q a.le b.le,Tune.mul_val]
    by_cases h : (tag X w).lit
    · simp [Tone.bit_lit h,Tone.bit_lit (lit_of b.le h)]
    · simp [Tone.bit_not h])

def cadence : (Tone.aces X).Tube n where
  val := clavier q
  sharp := by
    intro i f h
    refine tag_short h _ ?_
    intro e x
    change ((tag X (f.obj M)).bit * (phrase q (f.obj L) (f.obj M)).val) x ≠ 0
    rw [Tone.bit_lit (show (tag X _).lit from e), one_mul]
    exact Tune.nonzero _ _

theorem cadence_val {v w} (f : v ⟶ w) :
    ((cadence q).val.map f).val = (tag X w).bit * (phrase q v w).val := rfl

/-! ### One axis -/

abbrev tailArrow (X : QP ℚ) : Tone.top X ⟶ Tone.off X := Tone.null _ _

private theorem walk_tag (v : Tri 1) :
    tag X v = Peg.choose (Tone.top X) (Tone.top X) (Tone.off X) (v.c 0) := by
  have : script v = ∅ ↔ v.c 0 ≠ .R := by
    rw [Set.eq_empty_iff_forall_notMem, Fin.forall_fin_one, mem_script]
  apply Tone.ext
  apply propext
  rw [lit_tag, this]
  cases v.c 0 <;> simp [Peg.choose]

private theorem walk_val (q : Tune X) (i : Tone.top X ⟶ Tone.top X) (hi : i.val = q.val)
    {a b} (f : a ⟶ b) :
    ((Peg.walk i (tailArrow X)).map f).val =
      (Peg.choose (Tone.top X) (Tone.top X) (Tone.off X) b).bit * (pass q a b).val := by
  cases f using Peg.paths with
  | id a =>
    rw [CategoryTheory.Functor.map_id, Tone.id_val,pass_self,Tune.one_val,mul_one]
    rfl
  | lm =>
    change i.val = (Tone.top X).bit * q.val
    rw [hi,Tone.bit_lit Tone.lit_top,one_mul]
  | _ =>
    rw [Tone.right_van _ (show ¬ (Tone.off X).lit from id)]
    simp [Peg.choose,Tone.bit_not Tone.not_lit_off]

theorem cadence_one (q : Tune X) (i : Tone.top X ⟶ Tone.top X)
    (hi : i.val = q.val) (hs : (Tone.aces X).short i (tailArrow X)) :
    cadence (fun _ : Fin 1 => q) = (Tone.aces X).bar i (tailArrow X) hs := by
  refine Tube.ext (Tone.fit (D := Tone X) (fun f => Tone.Hom.val f) Tone.hom_ext walk_tag ?_)
  intro v w f
  rw [cadence_val, walk_tag]
  rw [phrase, Fintype.prod_unique]
  exact (walk_val q i hi (once.map f)).symm

def stroke (q : Tune X) : (Tone.aces X).Stamp 1 :=
  (Tone.aces X).step q.iso.hom (tailArrow X)
    ⟨Iff.rfl, id, fun _ => q.nonzero⟩ ⟨Iff.rfl,id,fun _ x => by
      rw [Tone.id_val,Tone.bit_lit Tone.lit_top]
      exact one_ne_zero⟩

theorem stroke_val (q : Tune X) :
    (stroke q).val =
      dot (cadence (fun _ => q)) - dot (cadence (fun _ => 1)) := by
  simp only [stroke,Aces.step]
  rw [←cadence_one q _ rfl, ←cadence_one (1 : Tune X) (𝟙 _) (by
    rw [Tone.id_val, Tone.bit_lit Tone.lit_top,Tune.one_val])]

theorem stamp_stroke (q : Tune X) :
    (Tone.aces X).stamp (stroke q) = (Tone.aces X).loop q.iso :=
  stamp_step _ _ (Tone.hom_ext (by simp [tailArrow])) _ _

/-! ### Product -/

variable {m k : ℕ} (s : Split m k n)

private theorem script_empty (v : Tri n) :
    script v = ∅ ↔ ∀ i, v.c i ≠ R := Set.eq_empty_iff_forall_notMem

theorem tag_split (v : Tri n) :
    tag X v = tag X ((project s.l).obj v) * tag X ((project s.r).obj v) := by
  refine Tone.ext (propext ?_)
  simp only [Tone.lit_mul, lit_tag, script_empty, project_c]
  exact ⟨fun h => ⟨fun _ => h _,fun _ => h _⟩, fun h i => by
    rcases s.either i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact h.1 j
    · exact h.2 j⟩

theorem phrase_split (v w : Tri n) :
    phrase q v w =
      phrase (q ∘ s.l) ((project s.l).obj v) ((project s.l).obj w) *
      phrase (q ∘ s.r) ((project s.r).obj v) ((project s.r).obj w) := by
  rcases s with ⟨rfl⟩
  exact Fin.prod_univ_add _

abbrev seam (X : QP ℚ) (s : Split m k n) :=
  loom (Tone.aces X) (Tone.aces X) s ⋙ (Tone.ok_tensor X).on n

theorem cadence_split :
    cadence q = (seam X s).obj (cadence (q ∘ s.l), cadence (q ∘ s.r)) := by
  refine Tube.ext (Tone.fit (D := Tone X) (fun f => Tone.Hom.val f)
    Tone.hom_ext (tag_split s) ?_)
  intro v w f
  rw [cadence_val, tag_split s, Tone.bit_mul, phrase_split q s, Tune.mul_val,
    mul_mul_mul_comm]
  rfl

theorem stepSplit (n) : Split 1 n (n+1) := ⟨Nat.add_comm ..⟩

@[simp] theorem step_l (i) : (stepSplit n).l i = 0 := by
  rw [Subsingleton.elim i 0]; rfl

@[simp] theorem step_r (i) : (stepSplit n).r i = i.succ := by
  ext; exact Nat.add_comm ..

/-- Product of steps. -/
def melody : {n : ℕ} → (Fin (n+1) → Tune X) → (Tone.aces X).Stamp (n+1)
  | 0, p => stroke (p 0)
  | n+1, p => (Tone.ok_tensor X).post
      (paste (stepSplit (n+1)) (stroke (p 0)) (melody (p ∘ Fin.succ)))

theorem stamp_melody_one (p : Fin 1 → Tune X) :
    (Tone.aces X).stamp (melody p) = (Tone.aces X).loop (p 0).iso := by
  rw [melody,stamp_stroke]

theorem stamp_melody_succ (p : Fin (n+2) → Tune X) :
    (Tone.aces X).stamp (melody p) =
      (Tone.ok_tensor X).tex (splitDegree (stepSplit (n+1)))
        ((Tone.aces X).loop (p 0).iso)
        ((Tone.aces X).stamp (melody (p ∘ Fin.succ))) := by
  rw [melody, ←OK.tex_stamp, stamp_stroke]

theorem stroke_wind (q : Tune X) :
    (stroke q).val = beat (fun s => dot (cadence fun _ => swing q s)) := by
  rw [stroke_val,beat_last]
  · simp [swing]
  · intro i hi; simp [swing,hi]

def swingAll (c : Score n) (j) := swing (q j) (c j)

private theorem cadence_pluck (p : Fin (n+1) → Tune X) (c : Score n) (s : Seat) :
    cadence (swingAll p (pluck 0 c s)) =
      (seam X (stepSplit n)).obj
        (cadence (fun _ => swing (p 0) s), cadence (swingAll (p ∘ Fin.succ) c)) := by
  have l : swingAll p (pluck 0 c s) ∘ (stepSplit n).l =
      fun _ => swing (p 0) s := by funext; simp [swingAll]
  have r : swingAll p (pluck 0 c s) ∘ (stepSplit n).r =
      swingAll (p ∘ Fin.succ) c := by funext; simp [swingAll]
  rw [cadence_split _ (stepSplit n), l,r]

theorem melody_val (p : Fin (n+1) → Tune X) :
    (melody p).val = wind (fun c => dot (cadence (swingAll p c))) := by
  induction n with
  | zero =>
    rw [melody, stroke_wind, wind_insert _ 0, wind_empty _ default]
    refine congrArg beat (funext fun s => congrArg (dot <| cadence ·) ?_)
    funext i
    rw [Subsingleton.elim i 0]
    simp [swingAll]
  | succ n ih =>
    rw [wind_insert _ 0, melody, OK.post_val, paste_val, ih, map_wind,map_wind]
    refine wind_congr fun c => ?_
    rw [stroke_wind]
    simp [beat,LinearMap.sum_apply,cadence_pluck,seam]

end Coupon


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
