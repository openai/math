module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitSquare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Drain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Spoke splitting on pins

The gap has no encounters modulo log p, so the guard in
the fence can be taken away from p. Apply band MV.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Log P3.Stars P4
variable {s : Setting}

section Fence

open P2
variable {x l r m : Spoke}

private lemma desire (h : Spoke.Bisect x l r m) {δ : ℝ} (d : 0 < δ)
    (gap : ∀ a b t s, l a t < x a t → r b s < x b s → δ ≤ |t - s|) :
    ∃ g, x.Fence l r g := by
  classical
  let ps := {p : Nat.Primes | p.val ≤ ⌈Real.exp x.span⌉₊}
  have fin : ps.Finite :=
    (Set.finite_Iic _).preimage (Subtype.val_injective.injOn)
  let F : Set (Place ℚ) := insert (.infinite ()) ((fun p : Nat.Primes => Place.finite p) '' ps)
  have hf : F.Finite := (fin.image _).insert _
  let c := max (x.wire δ) (x.height * (2*x.span))
  let g := Finsupp.onFinset hf.toFinset (fun v => if v ∈ F then c else 0) (by simp; exact fun _ m _ => m)
  refine ⟨g,h.fence d ?_ (fun a => gap a a) ?_ ?_ ?_⟩
  · intro a b t p q; simpa using d.trans_le (gap a b _ _ p q)
  · intro v; simp only [Finsupp.coe_zero,Pi.zero_apply,g,Finsupp.onFinset_apply]
    split
    · exact (h.valid.wire_nonneg d.le).trans (le_max_left ..)
    · exact le_rfl
  · simp [g,F,c]
  · intro p le
    have m : p ∈ ps :=
      Nat.cast_le.mp (((Real.log_le_iff_le_exp (by exact_mod_cast p.prop.pos)).mp le).trans
        (Nat.le_ceil _))
    have v : .finite p ∈ F := Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ m)
    simp [g,v,c]

private lemma cleared (h : Spoke.Bisect x l r m) {δ : ℝ} (d : 0 < δ)
    (gap : ∀ a b t u, l a t < x a t → r b u < x b u →
      ∀ k : ℤ, δ ≤ |t - u + k * s.k.l|) :
    ∃ g, x.Fence l r g ∧ g s.v = 0 := by
  classical
  obtain ⟨g,gf⟩ := desire h d fun a b t u p q => by simpa using gap a b t u p q 0
  have n := gf.nonneg
  obtain ⟨F,b⟩ := gf
  refine ⟨g.erase s.v, ⟨F,?_,Pole.isPin_uniform _,b.left,b.right,
    Pole.atLevel_uniform ..,?_⟩, by simp⟩
  · rw [← Pole.uniform_zero,Pole.uniform_le]
    intro v
    rw [Finsupp.erase_apply]
    split
    · exact le_rfl
    · exact n v
  intro w
  rw [Pole.down_uniform,Finsupp.erase_apply]
  split
  next e =>
    cases w with
    | infinite => cases e
    | finite w =>
      rw [Place.below,w.below_rat] at e
      have pe : Guard.period w = s.k.l :=
        congrArg (fun p : Nat.Primes => Real.log p) (Place.finite.inj e)
      rw [cost_fin_zero]; exact bot_le
      rintro a b p q ⟨k,eq,_⟩
      change -a.t + b.t = _ at eq
      rw [pe] at eq
      change 0 < (x.profile - l.profile) (F.liftTime a) at p
      change 0 < (x.profile - r.profile) (F.liftTime b) at q
      rw [Profile.sub_apply,h.valid.apply,h.l_valid.apply,sub_pos] at p
      rw [Profile.sub_apply,h.valid.apply,h.r_valid.apply,sub_pos] at q
      have less : 0 < |a.t - b.t + k * s.k.l| := d.trans_le (gap _ _ _ _ p q k)
      rw [← eq,show a.t-b.t+(-a.t+b.t) = 0 by ring,abs_zero] at less
      exact lt_irrefl _ less
  simpa [Pole.down_uniform] using b.bound w

end Fence

open SharedCat

namespace Gate
variable (g : Gate s) (p : Stamp)

abbrev book (w : Window) := (g.d.pair w).book p
abbrev badge (w : Window) := (g.d.pair w).badge p

lemma valid (w) : (g.book p w).Valid s.C := (g.d.pair w).book_valid p

lemma axes (w) : (g.book p w).axes s.C ⊆ g.d.face :=
  (g.badge p w).support.le

private lemma trim {v w} (l : v ≤ w) :
    (g.book p w).Trim (g.book p v) {g.d.leaf} := by
  apply Ribbon.plain_trim (g.book p w) (A := (g.d.pair w).toAster)
    (B := (g.d.pair v).toAster) rfl rfl
  · rintro _ rfl
    exact (g.d.leaf_iff _).mpr rfl
  · rintro i ⟨⟩
    simp only [Duo.pair]
    split; exact l
    exact le_rfl
  · rintro i n
    have : i ≠ g.d.leaf := n
    funext _
    simp [Duo.pair,this]

lemma restrict {v w} (l : v ≤ w) : (g.book p w).Restrict (g.book p v) :=
  (g.trim _ l).toRestrict

private lemma spoke (w) : (g.book p w).star.spoke g.d.leaf = monochrome w :=
  funext (fun _ => g.d.leaf_wind _)

private lemma fork :
    Ribbon.Forking (g.book p g.full) (g.book p g.a) (g.book p g.other) (g.book p g.y)
      g.d.leaf := by
  refine ⟨(Ribbon.mem_leaves _).mpr ((g.d.leaf_iff g.full).mpr rfl),
    g.trim p g.a_full,g.trim p g.other_full,g.trim p g.y_a,g.trim p g.y_other,?_⟩
  simp only [g.spoke p]
  apply P2.Seam.toProfile_injective
  ext z
  simp [P2.Profile.add_apply]
  have h w : (monochrome w).profile z = w z.t := (mono_spoke w).apply z
  simp only [h,full,other,Window.add_apply]
  ring

private lemma fence :
    ∃ w, Ribbon.Fenced (g.book p g.full) (g.book p g.a) (g.book p g.other) (g.book p g.y)
      g.d.leaf w ∧ w s.v = 0 := by
  have ar v := (g.valid p v).arithmetic
  obtain ⟨w,f,t⟩ := cleared (s:=s) ((g.fork p).flip.bisect (ar _) (ar _) (ar _) (ar _))
    (show (0:ℝ) < 1/1000 by norm_num) (by
      intro _ _ t u h k
      rw [g.spoke p,g.spoke p] at h k
      apply g.gap
      · change g.other t < g.full t at h
        simpa [other,full,g.split] using h
      · change g.a u < g.full u at k
        simpa [full] using k)
  exact ⟨w,⟨g.fork p,f.flip⟩,t⟩

abbrev side (w v) := (g.badge p w).res (g.badge p v)

abbrev high := (g.d.pair 0).rim

private lemma side_eq {w v} (e : (g.book p w).Restrict (g.book p v)) :
    g.side p w v = e.drain (g.valid p w) (g.valid p v) s.v (0:ℤ) g.high :=
  (e.res_app (g.valid p w) (g.valid p v) s.v (0:ℤ) g.high).symm

lemma smallSquare :
    ∃ j : SplitSquare (g.side p g.full g.a) (g.side p g.full g.other)
      (g.side p g.a g.y) (g.side p g.other g.y),
      s.Over g.d.face j.a ∧ s.Over g.d.face j.b ∧ s.Over g.d.face j.s := by
  obtain ⟨_,f,t⟩ := g.fence p
  rw [g.side_eq p f.xl.toRestrict,g.side_eq p f.xr.toRestrict,g.side_eq p f.lm.toRestrict,
    g.side_eq p f.rm.toRestrict]
  exact f.splitB (g.valid p _) (g.valid p _) (g.valid p _) (g.valid p _) t (0:ℤ) g.high
    g.d.face.finite_toSet (g.axes p _) (g.axes p _) (g.axes p _) (g.axes p _)

end Gate

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
