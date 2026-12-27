module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Stage

/-!
# Band identities via broadcasting operations

Operations parameterized by stored sensor weight `δ` and larger actual
price `s`. A comparison at any sufficiently large weight (bounded by a
root price) is enough. The broadcasting calculus does not require the
operations themselves to commute with restriction; that is used in the
constructor `Stage`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.Broadcasts
open _root_.CategoryTheory CategoryTheory P4 Pin SharedCat Wide Band.Hom

variable {C : Context} {b : Cabin C} {p : Nat.Primes} {n : ℕ}
variable {D : Sheet C} {a : Spokes} {h : b.Covers D a} {w y z : Wrd Unit}
variable {v : Place ℚ} {δ ε : b.bare p} {s r c d : Ceiling} {k l i j t : ℝ}

variable {f : b.Run p n a w y v δ}
variable {m : (D.music a w p n).band v ⟶ (D.music a y p n).band v}

lemma fits (u : h.Broadcasts s f m) : m.Fits (Toll.shift (s v)) :=
  fun _ => u.allows (by simp)

lemma strict (u : h.Broadcasts 0 f m) : m.Fits 1 := by simpa using u.fits

lemma mono (u : h.Broadcasts s f m) (sr : s ≤ r) : h.Broadcasts r f m where
  fee := u.fee.trans ((b.toll p a).monotone' sr)
  allows e := u.allows (e.trans (sub_le_sub le_rfl (sr v)))
  «says» x y e := u.says x y ((add_le_add le_rfl sr).trans e)

lemma relax (u : h.Broadcasts s f m) (e : δ ≤ ε) (e' : ε ≤ b.toll p a s) :
    h.Broadcasts s (fun t => (f t).relax e) m where
  fee := e'
  allows := u.allows
  «says» := u.says

lemma unique {g : b.Run p n a w y v ε} {q}
    (u : h.Broadcasts s f m) (u' : h.Broadcasts r g q)
    (eq : ∀ t x y h₁ h₂, (f t).app x y h₁ = (g t).app x y h₂) : m = q := by
  have us := u.mono (show s ≤ s ⊔ r from le_sup_left)
  have ur := u'.mono (show r ≤ s ⊔ r from le_sup_right)
  refine ext_fits us.fits ur.fits fun k l => ?_
  have x := dialB v k l
  have y := x.pay (s ⊔ r)
  convert (us.says x y le_rfl).unique (ur.says x y le_rfl) (eq ..) using 3 <;> simp

lemma unique' {g : b.Run p n a w y v δ} {q}
    (u : h.Broadcasts s f m) (u' : h.Broadcasts r g q)
    (eq : ∀ t, f t = g t) : m = q :=
  u.unique u' fun _ _ _ _ _ => by rw [eq]

lemma comp {g : b.Run p n a y z v ε} {q}
    (u : h.Broadcasts s f m) (u' : h.Broadcasts r g q) :
    h.Broadcasts (s+r) (fun t => (f t).comp (g t)) (m ≫ q) where
  fee := by rw [map_add]; exact add_le_add u.fee u'.fee
  allows e := (u.allows le_rfl).comp (u'.allows (by rwa [sub_sub, ← Finsupp.add_apply]))
  «says» {t c d _ _ _ _} x y e := by
    have z := x.pay s
    have e₂ : (c + s) + r ≤ d := by rw [add_assoc]; exact e
    have sq := (u.says x z le_rfl).comp (u'.says z y e₂)
    rw [app_app] at sq
    rw [Sat.comp_app _ _ (b.chord_pay p D a u.fee (le_refl (c+s)))
      (b.chord_pay p D a u'.fee e₂)]
    exact sq

lemma id :
    h.Broadcasts (p := p) (n := n) (w := w) (z := w) (v := v)
      0 (fun _ => Sat.id _) (𝟙 _) where
  fee := by simp
  allows e := Allows.id _ (by simpa using e)
  «says» x y e := by
    have xy := (add_zero _).symm.le.trans e
    rw [app_id _ (x.start y xy) (x.stop y xy le_rfl)]
    exact (h.sings_tr w p n x y xy _).says_map

lemma sum {ι : Type*} [Fintype ι] {f : ι → b.Run p n a w y v δ} {m : ι → _}
    (u : ∀ i, h.Broadcasts s (f i) (m i)) (fee : δ ≤ b.toll p a s) :
    h.Broadcasts s (fun t => ∑ i, f i t) (∑ i, m i) where
  fee := fee
  allows e := Allows.sum _ _ fun i => (u i).allows e
  «says» x y e := by
    rw [app_sum _ _ (fun i => (u i).allows ((x.pay s).start y e))
      (fun i => (u i).allows ((x.pay s).stop y e le_rfl)), Sat.sum_app]
    exact Tape.Says.sum fun i => (u i).says x y e

lemma add {g : b.Run p n a w y v δ} {q}
    (u : h.Broadcasts s f m) (u' : h.Broadcasts s g q) :
    h.Broadcasts s (fun t => f t + g t) (m+q) where
  fee := u.fee
  allows e := (u.allows e).add (u'.allows e)
  «says» x y e := by
    have hx := (x.pay s).start y e
    have hy := (x.pay s).stop y e le_rfl
    rw [app_add (u.allows hx) (u.allows hy) (u'.allows hx) (u'.allows hy)]
    exact (u.says x y e).add (u'.says x y e)

lemma zero (fee : δ ≤ b.toll p a s) :
    h.Broadcasts (n := n) (w := w) (z := z) (v := v) (δ := δ) s (fun _ => 0) 0 where
  fee := fee
  allows _ := by simp
  «says» _ _ _ := by rw [app_zero, Sat.zero_app]; exact Tape.says_zero ..

lemma says_standard (u : h.Broadcasts 0 f m) (x : Dial v t c k l) :
    (h.tapeD w p n x).Says (h.tapeD y p n x)
      ((f t).app _ _ (b.chord_pay p D a u.fee (add_zero c).le))
      (m.app (u.strict.refl k) (u.strict.refl l)) :=
  u.says x x (add_zero c).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.Broadcasts
