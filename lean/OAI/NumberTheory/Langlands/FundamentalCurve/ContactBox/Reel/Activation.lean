module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Active stages from a reel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {R : Ac.{0}} [Tensor R]

namespace Reel

variable {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K]

/-- Input is a cut or a time. -/
abbrev KeyIn (S : WireSys R) (U : R) := S.pred U ⊕ ℝ

/-- Window reading. -/
def watch (p : WinRead S) {U} : KeyIn S U → p.pred U
  | .inl x => p.sp x
  | .inr t => p.mark t U

variable (z : Reel S K)

/-- Sector projection. -/
def project (e : z.Color) (d : ℝ) {U} : KeyIn S U → S.pred (U ⊗ₒ z.W (z.slot e d))
  | .inl x => z.wind e d x
  | .inr t => S.ten.lcyl U (z.dial e d t)

variable {I C : Type} [Finite I] [Finite C] (i : I) (r : Line z.σ (ExceptOne i) C)

def base (c : C) (A : Light K) : S.pred (z.room r) :=
  put z.W S.ten (r.car c) (z.film (r.v.label c) A)

open Classical in
def signal : Seed K I C → KeyIn S (z.room r)
  | .axis j t => if h : j = i then .inr t else .inl (z.cut r (.axis ⟨j,h⟩ t))
  | .rail c b a => .inl (z.cut r (.rail c b a))
  | .packet j c A => if h : j = i then .inl (z.base i r c A)
    else .inl (z.cut r (.packet ⟨j,h⟩ c A))

def cue : Key K I C → KeyIn S (z.room r)
  | .bot => .inl ⊤
  | .top => .inl ⊥
  | .lit g => z.signal i r g

lemma signal_axis (t) : z.signal i r (.axis i t) = .inr t := dite_eq_left rfl
lemma signal_packet (c A) : z.signal i r (.packet i c A) = .inl (z.base i r c A) := dite_eq_left rfl

lemma signal_passive {s t} {g} (hg : Seed.In s t g) (hi : i ∉ s) :
    ∃ k, Seed.In (Subtype.val ⁻¹' s) t k ∧ z.signal i r g = .inl (z.cut r k) := by
  cases g with
  | axis j =>
    have : j ≠ i := by rintro rfl; exact hi hg
    exact ⟨.axis ⟨j,this⟩ _,hg,dite_eq_right this⟩
  | rail => exact ⟨.rail ..,hg,rfl⟩
  | packet j =>
    have : j ≠ i := by rintro rfl; exact hi hg.1
    exact ⟨.packet ⟨j,this⟩ _ _,hg,dite_eq_right this⟩

variable (p : WinRead S)

/-- Active stage; on the residual positions `r`, read through a window. -/
def play : Stage K I C where
  L := Tint (p.pred (z.room r))
  lit g := rev (watch p (z.signal i r g))

lemma play_mark (t) : (z.play i r p).axis i t = rev (p.mark t _) := by
  change rev (watch p (z.signal ..)) = _
  rw [signal_axis]; rfl

lemma play_base (c A) : (z.play i r p).packet i c A = rev (p.sp (z.base i r c A)) := by
  change rev (watch p (z.signal ..)) = _
  rw [signal_packet]; rfl

variable {p} {d : ℝ}

lemma play_read (g : p.Good d) (x) :
    (z.play i r p).read x = rev (x.dual.eval (watch p ∘ z.cue i r)) := by
  induction x with
  | leaf k =>
    cases k with
    | bot => exact congrArg rev g.sp_top.symm
    | top => exact congrArg rev g.sp_bot.symm
    | lit => rfl
  | sup _ _ a b => exact congrArg₂ (· ⊔ ·) a b
  | inf _ _ a b => exact congrArg₂ (· ⊓ ·) a b

lemma play_score (g : p.Good d) (x) :
    (z.play i r p).score x = rk (rev (x.dual.eval (watch p ∘ z.cue i r))) := by
  rw [Stage.score,play_read _ _ _ g]
  rfl

variable {z i}

namespace Valid

open Combinatorics.Langlands

variable (h : z.Valid)
include h

open Ctx

lemma raw_lift (l : Line z.σ I C) (i : I)
    {x : S.pred (z.room (l.erase i))} (hx : z.clear.mem x) :
    put z.W S.ten (l.finish i) (z.project (l.shade i) (l.w i) (.inl x)) = put z.W S.ten (l.tail i) x := by
  rw [project,h.cylinder _ (l.w.pos _) hx, ← l.finish_left, put_trans, put_left]

lemma raw_signal (l : Line z.σ I C) (i g) :
    put z.W S.ten (l.finish i) (z.project (l.shade i) (l.w i) (z.signal i (l.erase i) g)) = z.cut l g := by
  cases g with
  | axis j t =>
    by_cases e : j = i
    · subst j
      rw [signal_axis,project,Reel.cut,← l.finish_right, put_trans, put_right]
    rw [signal, dite_eq_right e, h.raw_lift l i (h.cut _ _),Reel.cut,Reel.cut,← put_trans,l.tail_lane]
    rfl
  | rail =>
    rw [signal, h.raw_lift l i (h.cut _ _), Reel.cut, Reel.cut, ← put_trans, l.tail_car]
    rfl
  | packet j c A =>
    by_cases e : j = i
    · subst j
      rw [signal_packet, project, base, ← h.place _ (l.w.pos _), ← put_trans,l.finish_both]
      rfl
    rw [signal, dite_eq_right e, h.raw_lift l i (h.cut _ _),Reel.cut,Reel.cut,← put_trans,l.tail_both]
    rfl

lemma raw_read (l : Line z.σ I C) (i : I) (x) :
    (z.raw l).read x = rev (put z.W S.ten (l.finish i)
      (x.dual.eval (z.project (l.shade i) (l.w i) ∘ z.cue i (l.erase i)))) := by
  induction x with
  | leaf k =>
    cases k with
    | bot =>
      change rev ⊤ = rev (put z.W S.ten (l.finish i) (z.project (l.shade i) (l.w i) (.inl ⊤)))
      rw [h.raw_lift l i z.clear.top,map_top]
    | top =>
      change rev ⊥ = rev (put z.W S.ten (l.finish i) (z.project (l.shade i) (l.w i) (.inl ⊥)))
      rw [h.raw_lift l i z.clear.bot,map_bot]
    | lit g => exact congrArg rev (h.raw_signal l i g).symm
  | sup _ _ a b => rw [LatExpr.dual, LatExpr.eval_inf,map_inf]; exact congrArg₂ (· ⊔ ·) a b
  | inf _ _ a b => rw [LatExpr.dual, LatExpr.eval_sup,map_sup]; exact congrArg₂ (· ⊓ ·) a b

lemma raw_score (l : Line z.σ I C) (i : I) (x) :
    (z.raw l).score x = rk (rev (x.dual.eval (z.project (l.shade i) (l.w i) ∘ z.cue i (l.erase i)))) := by
  rw [Stage.score,h.raw_read l i]
  exact tint_wire _ _ (h.room l) _

variable (l : Line z.σ I C) (i : I) (g : p.Good d) (light : p.Lights z.clear)
include g light

lemma passive_read {x : Script K I C} (hx : x.In {i}ᶜ Set.univ) :
    ∃ a, z.clear.mem a ∧ (z.play i (l.erase i) p).read x = rev (p.sp a) ∧
      (z.raw l).read x = rev (put z.W S.ten (l.tail i) a) := by
  induction hx with
  | bot => exact ⟨_,z.clear.top,by rw [g.sp_top]; rfl, by rw [map_top]; rfl⟩
  | top => exact ⟨_,z.clear.bot,by rw [g.sp_bot]; rfl, by rw [map_bot]; rfl⟩
  | @lit k hk =>
    obtain ⟨a,_,e⟩ := z.signal_passive i (l.erase i) hk (by simp)
    refine ⟨_,h.cut _ a,?_,?_⟩
    · change rev (watch p (z.signal ..)) = _
      rw [e]; rfl
    · change rev (z.cut l k) = _
      rw [← h.raw_signal l i,e,h.raw_lift l i (h.cut _ _)]
  | sup _ _ ha hb =>
    obtain ⟨_,m,a,a'⟩ := ha
    obtain ⟨_,n,b,b'⟩ := hb
    exact ⟨_,z.clear.inf m n,by rw [light.sp_inf m n]; exact congrArg₂ (· ⊔ ·) a b,
      by rw [map_inf]; exact congrArg₂ (· ⊔ ·) a' b'⟩
  | inf _ _ ha hb =>
    obtain ⟨_,m,a,a'⟩ := ha
    obtain ⟨_,n,b,b'⟩ := hb
    exact ⟨_,z.clear.sup m n,by rw [light.sp_sup m n]; exact congrArg₂ (· ⊓ ·) a b,
      by rw [map_sup]; exact congrArg₂ (· ⊓ ·) a' b'⟩

lemma passive (hd : 0 < d) : (z.play i (l.erase i) p).Passive (z.raw l) i := by
  intro x hx
  obtain ⟨a,_,u,v⟩ := h.passive_read l i g light hx
  rw [Stage.score,Stage.score,u,v]
  exact (tint_sp g hd _).trans (tint_wire _ _ (h.room l) a).symm

end Valid

/-! ### More formulas for active seeds and footprint -/

variable (z i)

lemma play_car (g : p.Good d) (c A) :
    (z.play i r p).packet i c A =
      rev (put z.W p.ten (r.car c) (p.sp (z.film (r.v.label c) A))) := by
  rw [play_base,base,put_sp _ g]

lemma play_rail (g : p.Good d) (c b a) :
    (z.play i r p).rail c b a =
      rev (put z.W p.ten (r.car c) (p.sp (z.rail (r.v.label c) b a))) :=
  congrArg rev (put_sp _ g _ _)

lemma play_other (g : p.Good d) (j : ExceptOne i) (c A) :
    (z.play i r p).packet j c A = rev (put z.W p.ten (r.both j c)
      (p.sp (z.wind (r.shade j) (r.w j) (z.film (r.v.label c) A)))) := by
  change rev (watch p (z.signal i r (.packet ..))) = _
  rw [signal, dite_eq_right j.property,watch,cut,put_sp _ g]

lemma play_lane (g : p.Good d) (j : ExceptOne i) (t) :
    (z.play i r p).axis j t =
      rev (put z.W p.ten (r.lane j) (p.sp (z.dial (r.shade j) (r.w j) t))) := by
  change rev (watch p (z.signal i r (.axis ..))) = _
  rw [signal,dite_eq_right j.property,watch,cut,put_sp _ g]

lemma play_held (g : p.Good d) {X : Ctx Cartridge} {e : X.Emb r.ctx} {s t}
    (h : r.Holds e (Subtype.val ⁻¹' s) t)
    {k} (hk : Seed.In (insert i s) t k) :
    ∃ x, (z.play i r p).lit k = rev (put z.W p.ten e x) := by
  have sub {Y} {f : Ctx.Emb Y r.ctx} (le : f.Sub e) (y) :
      ∃ x, rev (put z.W p.ten f y) = rev (put z.W p.ten e x) := by
    obtain ⟨x,hx⟩ := put_sub z.W p.ten le y
    exact ⟨_,congrArg rev hx.symm⟩
  cases k with
  | axis j a =>
    change ∃ _, (z.play i r p).axis j a = _
    by_cases n : j = i
    · subst j; rw [play_mark]
      exact ⟨_,congrArg rev (put_mark _ g _ _).symm⟩
    let q : ExceptOne i := ⟨j,n⟩
    rw [z.play_lane i r g q]
    exact sub (h.lanes q (show j ∈ s from Set.mem_of_mem_insert_of_ne hk n)) _
  | rail c b a =>
    change ∃ _, (z.play i r p).rail c b a = _
    rw [play_rail _ _ _ g]
    exact sub (h.cars c hk) _
  | packet j c A =>
    change ∃ _, (z.play i r p).packet j c A = _
    by_cases n : j = i
    · subst j; rw [play_car _ _ _ g]
      exact sub (h.cars c hk.2) _
    let q : ExceptOne i := ⟨j,n⟩
    rw [z.play_other i r g q]
    exact sub (h.both (i := q) (show j ∈ s from Set.mem_of_mem_insert_of_ne hk.1 n) hk.2) _

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
