module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mid


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open scoped NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ M : Type} {s : Finset (FPlace F)}

/-- Family of local systems. -/
@[instance_reducible] def World (s : Finset (FPlace F)) (Λ : Type) :=
  ∀ v : s, Reel DeskIx (CPlus v.val.p) Λ

namespace World

def pair (X : World s Λ) (Y : World s M) : World s (Λ × M) :=
  fun v => Reel.pair (X v) (Y v)

def change (X : World s Λ) (e : M ≃ Λ) : World s M :=
  fun v => Reel.pull e (X v)

def reps (J : Type) [Fintype J] (X : World s Λ) : World s (J → Λ) :=
  fun v => Reel.reps J (X v)

instance : One (World s Λ) := ⟨fun _ => 1⟩

def mass (s : Finset (FPlace F)) := ∑ v : s, wf v.val

variable [Finite Λ] [Finite M]
variable {a : Base} {c : ℝ≥0} {L S : World s Λ} {L' S' : World s M} {p q : ℝ}

def Stable (L : World s Λ) : Prop :=
  ∀ u : Submean F, ∀ hu : u.place ∈ s, u.lens.Stable (L ⟨_,hu⟩)

/-- Single-lane certificate. -/
def Link (a : Base) (c : ℝ≥0) (L S : World s Λ) (p : ℝ) : Prop :=
  ∃ (Y : Mid F Λ) (i j : ℝ),
    Y.height + mass s * (j - i) ≤ p ∧
    ∀ u : Submean F, ∀ hu : u.place ∈ s,
      u.lens.Depth (L ⟨_,hu⟩) (Y.run a c u.place)
        (Y.base u + c*i - u.lens.pin (L ⟨_,hu⟩)) ∧
      u.lens.Depth (Y.run a 1 u.place) (S ⟨_,hu⟩)
        (u.lens.pin (S ⟨_,hu⟩) - Y.base u - j)

/-- Certificate on sufficiently divisible powers. -/
structure Cert (a : Base) (c : ℝ≥0) (L S : World s Λ) (p : ℝ) : Prop where
  long : L.Stable
  short : S.Stable
  lanes : ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, 0 < k → n ∣ k →
    Link a c (L.reps (Fin k)) (S.reps (Fin k)) (k*p)

lemma Link.mono (h : Link a c L S p) (le : p ≤ q) : Link a c L S q := by
  obtain ⟨Y,i,j,r,g⟩ := h; exact ⟨Y,i,j,r.trans le,g⟩

lemma Link.change (h : Link a c L S p) (e : M ≃ Λ) :
    Link a c (L.change e) (S.change e) p := by
  obtain ⟨Y,i,j,r,g⟩ := h
  refine ⟨Y.change e,i,j,r,fun u hu => ?_⟩
  simp only [World.change, Mid.run_change, Lens.pin_equiv]
  exact ⟨(g u hu).1.equiv e, (g u hu).2.equiv e⟩

lemma Link.pair [Nonempty Λ] [Nonempty M] (h : Link a c L S p) (k : Link a c L' S' q) :
    Link a c (L.pair L') (S.pair S') (p+q) := by
  obtain ⟨Y,i,j,r,g⟩ := h
  obtain ⟨Y',i',j',r',g'⟩ := k
  refine ⟨Y.pair Y',i+i',j+j',?_,fun u hu => ?_⟩
  · linarith only [r,r',Y.height_pair Y']
  obtain ⟨b,e⟩ := g u hu
  obtain ⟨b',e'⟩ := g' u hu
  simp only [World.pair,Mid.run_pair,Mid.base_pair,
    b.left.pin_pair b'.left,e.right.pin_pair e'.right]
  constructor
  · convert b.pair b' using 1; ring
  · convert e.pair e' using 1; ring

lemma Link.unit [Unique Λ] (a : Base) (c : ℝ≥0) :
    Link a c (1 : World s Λ) 1 0 := by
  have record (v : FPlace F) x :
      (Reel.record x id : Reel DeskIx (CPlus v.p) Λ) = 1 := by
    rw [show (id : Λ → Λ) = fun _ => default by funext; exact Subsingleton.elim ..,
      Reel.record_const]
  refine ⟨.full .zero,0,0, by simp, fun u hu => ?_⟩
  have t (d) : Config.play (0 : Config F Λ) d u.place = 1 := Config.reel_zero _
  rw [Mid.run_full,Mid.run_full,t,t,record,record,mul_one, Mid.base_full,
    show (1 : World s Λ) ⟨_,hu⟩ = 1 from rfl,Lens.pin,record,mul_one,
    (u.lens.good_one).2,mul_zero,add_zero,sub_zero,sub_zero]
  exact ⟨u.lens.stable_unit.refl,u.lens.stable_unit.refl⟩

variable (J : Type) [Fintype J]

lemma Link.reps [Nonempty Λ] (h : Link a c L S p) :
    Link a c (L.reps J) (S.reps J) (Fintype.card J*p) := by
  classical
  induction e : Fintype.card J using Nat.strong_induction_on generalizing J with
  | h n ih =>
  subst n
  cases isEmpty_or_nonempty J with
  | inl _ =>
    have zero (X : World s Λ) : X.reps J = 1 :=
      funext fun _ => Reel.reps_empty ..
    rw [zero,zero,Fintype.card_eq_zero, Nat.cast_zero,zero_mul]
    exact unit a c
  | inr ne =>
    let j := ne.some
    let I := {i // i ≠ j}
    have lt : Fintype.card I < Fintype.card J :=
      Fintype.card_subtype_lt (x:=j) (by simp)
    have g := (h.pair (ih _ lt I rfl)).change (Equiv.piSplitAt j (fun _ => Λ))
    have val : Fintype.card J * p = p + Fintype.card I * p := by
      simpa [I] using Fintype.sum_eq_add_sum_subtype_ne (fun _ => p) j
    rw [val]
    convert g using 1 <;> exact funext fun _ => Reel.reps_split ..

lemma Link.cert [Nonempty Λ] (h : Link a c L S p) : Cert a c L S p := by
  refine ⟨?_,?_,1,by decide,fun k _ _ => by simpa using h.reps (Fin k)⟩
  · obtain ⟨_,_,_,_,g⟩ := h; exact fun u hu => (g u hu).1.left
  · obtain ⟨_,_,_,_,g⟩ := h; exact fun u hu => (g u hu).2.right

lemma Cert.change (h : Cert a c L S p) (e : M ≃ Λ) :
    Cert a c (L.change e) (S.change e) p := by
  obtain ⟨l,s,n,pos,h⟩ := h
  refine ⟨fun u hu => (l u hu).equiv e, fun u hu => (s u hu).equiv e,
    n,pos,fun k hk d => ?_⟩
  convert (h k hk d).change ((Equiv.refl _).arrowCongr e) using 1 <;>
    exact funext fun _ => Reel.reps_equiv ..

lemma Cert.pair [Nonempty Λ] [Nonempty M] (h : Cert a c L S p) (k : Cert a c L' S' q) :
    Cert a c (L.pair L') (S.pair S') (p+q) := by
  obtain ⟨l,s,n,hn,h⟩ := h
  obtain ⟨l',s',n',hn',k⟩ := k
  refine ⟨fun u hu => (l u hu).pair (l' u hu), fun u hu => (s u hu).pair (s' u hu),
    n*n', Nat.mul_pos hn hn',fun m hm d => ?_⟩
  rw [mul_add]
  convert ((h m hm (dvd_of_mul_right_dvd d)).pair (k m hm (dvd_of_mul_left_dvd d))).change
    (Equiv.arrowProdEquivProdArrow ..) using 1 <;>
      exact funext fun _ => Reel.reps_pair ..

lemma Cert.reps [Nonempty Λ] (h : Cert a c L S p) :
    Cert a c (L.reps J) (S.reps J) (Fintype.card J*p) := by
  obtain ⟨l,s,n,pos,h⟩ := h
  refine ⟨fun u hu => (l u hu).reps J, fun u hu => (s u hu).reps J,
    n,pos,fun k hk d => ?_⟩
  rw [mul_left_comm]
  convert ((h k hk d).reps J).change (Equiv.piComm (fun _ _ => Λ)) using 1
  all_goals
    funext v
    simp only [World.reps,World.change,Reel.reps_def,map_prod,Reel.pull_pull]
    rw [Finset.prod_comm]; rfl

/-- Testing world built from a static configuration, at any dilation. -/
def test (s : Finset (FPlace F)) (W : Config F Λ) (d : ℝ≥0) : World s Λ :=
  fun v => W.play d v.val

/-- Pressure with reference subtraction. -/
def net (L T : World s Λ) (u : Submean F) (hu : u.place ∈ s) :=
  u.lens.press (L ⟨_,hu⟩ * T ⟨_,hu⟩) - u.lens.pin (L ⟨_,hu⟩)

lemma Stable.net_reps [Nonempty Λ] {T : World s Λ} (h : L.Stable) (k : T.Stable) (u hu) :
    (L.reps J).net (T.reps J) u hu = Fintype.card J * L.net T u hu := by
  unfold net reps
  rw [← map_mul, (((h u hu).cross (k u hu)).reps J).2, (h u hu).pin_reps J, mul_sub]

variable [Nonempty Λ]

lemma Link.exchange (h : Link a c L S p) (hc : 0 < (c:ℝ)) {W : Config F Λ}
    (paid : W.Fixed q)
    (hl : (test s W c).Stable) (hs : (test s W 1).Stable)
    (u : Submean F) (hu : u.place ∈ s) :
    mass s * (L.net (test s W c) u hu / c) ≤
      (∑ v : s, wf v.val * S.net (test s W 1) (.full v.val) v.property) + (p+q) := by
  obtain ⟨Y,i,j,h,g⟩ := h
  obtain ⟨r,hi,lo⟩ := Y.gap a s paid
  have l : L.net (test s W c) u hu / c ≤ r-i := by
    apply (div_le_iff₀ hc).mpr
    have d := (g u hu).1.le (hl u hu)
    specialize hi c u
    unfold Mid.gain at hi
    unfold net
    unfold test at *
    linarith only [hi,d]
  have short (v : Submean F) (hv : v.place ∈ s) :
      r - i ≤ S.net (test s W 1) v hv + (r - Y.gain a W 1 v + (j - i)) := by
    have d := (g v hv).2.le (hs v hv)
    unfold net Mid.gain
    unfold test at *
    linarith only [d]
  have est := Finset.sum_le_sum (s:=Finset.univ) fun (v:s) _ =>
    mul_le_mul_of_nonneg_left (l.trans (short (.full v.val) v.property)) (wf_pos v.val).le
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at est
  rw [← mass] at est
  exact est.trans (add_le_add le_rfl (by linarith only [h,lo]))

omit [Nonempty Λ] in
lemma Stable.reps (h : L.Stable) : (L.reps J).Stable :=
  fun u hu => (h u hu).reps J

/-- Comparison with a fixed arithmetic test configuration, using a dilation of
the test on the Long side and the test itself on the Short side. The Long price
may use any reweight. -/
theorem Cert.exchange (h : Cert a c L S p) (hc : 0 < (c:ℝ)) {W : Config F Λ}
    (paid : W.Fixed q)
    (hl : (test s W c).Stable) (hs : (test s W 1).Stable)
    (u : Submean F) (hu : u.place ∈ s) :
    mass s * (L.net (test s W c) u hu / c) ≤
      (∑ v : s, wf v.val * S.net (test s W 1) (.full v.val) v.property) + (p+q) := by
  obtain ⟨k,hk,g⟩ := h.lanes
  specialize g k hk (dvd_refl _)
  let V := ∑ i : Fin k, W.pull (fun f : Fin k → Λ => f i)
  have bill : V.Fixed (k*q) := by
    simpa using Config.Fixed.sum Finset.univ (fun i => paid.pull (fun f : Fin k → Λ => f i))
  have tests (d) : test s V d = (test s W d).reps (Fin k) := by
    funext v
    simp [test,V,World.reps,Config.play_sum,Config.play_pull,Reel.reps_def]
  have e := g.exchange hc bill (by rw [tests];exact hl.reps _) (by rw [tests];exact hs.reps _) u hu
  simp_rw [tests,h.long.net_reps _ hl,h.short.net_reps _ hs,Fintype.card_fin] at e
  rw [mul_div_assoc] at e
  simp_rw [mul_left_comm _ (k:ℝ), ← Finset.mul_sum, ← mul_add] at e
  exact le_of_mul_le_mul_left e (by positivity)

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
