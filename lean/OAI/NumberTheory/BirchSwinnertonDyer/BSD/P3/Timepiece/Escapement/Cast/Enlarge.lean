module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Show

/-!
# Growth and spectator send
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

namespace Cast

open Category Preadditive Ramp

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I : Type}
variable {J : Type} {W : C}

theorem Pad.lull (e : I ↪ J) : Pad e passive (Cast.lull I) (Cast.lull J) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

structure Enlarge (e : I ↪ J) (F : Show W I) (G : Show W J) where
  go : ∀ {x y}, Pad e passive x y → (F.obj x ⟶ G.obj y)
  natural : ∀ {x x' y y'} (a : Pad e passive x y) (b : Pad e passive x' y') (h : x ≤ x'),
    F.arr h ≫ go b = go a ≫ G.arr (a.le b h)
  home : F.iso.hom ≫ go (Pad.lull _) = G.iso.hom

structure Spare (e : I ↪ J) (k : J) : Prop where
  fresh : k ∉ Set.range e
  exhaust : ∀ j, j ≠ k → j ∈ Set.range e

variable {e : I ↪ J} {k : J}

theorem Spare.ne (h : Spare e k) (i : I) : e i ≠ k :=
  fun eq ↦ h.fresh ⟨_, eq⟩

theorem Spare.lane (h : Spare e k) (s : J → Seg) (n : ℤ) :
    ∃ y, ∃ (l : Dance C y (screen s)),
      Pad e passive (screen (s ∘ e)) y ∧ Lone k (send (s k) n) l := by
  obtain ⟨y, p⟩ := Pad.nonempty e passive (screen (s ∘ e))
  obtain ⟨l, q⟩ := exists_solo y (screen s) k (send (C := C) (s k) n)
    (p.away k h.fresh) rfl (fun j ne ↦ by obtain ⟨i, rfl⟩ := h.exhaust j ne; exact p.at_e i)
  exact ⟨y, l, p, q⟩

variable [Fintype I] [Fintype J]

namespace Enlarge

variable {F : Show W I} {G : Show W J} (E : Enlarge e F G)

theorem fire {x x' : I → Act} {y y' : J → Act} {f : Dance C x x'} {g : Dance C y y'}
    (a : Pad e passive x y) (b : Pad e passive x' y') (h : Copies e f g) :
    F.fire f ≫ E.go b = E.go a ≫ G.fire g :=
  F.toStage.fire_nat G.toStage E.go E.natural a b h

omit [Fintype I] [Fintype J] in
theorem home' : E.go (Pad.lull _) ≫ G.iso.inv = F.iso.inv := by
  rw [← cancel_epi F.iso.hom, ← assoc, E.home]
  simp

include E in
theorem play (i : I) : G.play (e i) = F.play i := by
  ext g
  rw [G.play_eq, F.play_eq, ← E.home, assoc,
    ← assoc (E.go _), ← E.fire (Pad.lull _) (Pad.lull _) ((Pad.lull e).spin (.refl g)),
    assoc, E.home']

theorem send_into {s : I → Seg} {j : I → ℤ} {y : J → Act} {g : Dance C (lull J) y}
    (p : Pad e passive (screen s) y) (h : Copies e (sends s j) g) :
    F.send s j ≫ E.go p = G.iso.hom ≫ G.fire g := by
  rw [Show.send, assoc, E.fire (Pad.lull _) p h, ← assoc, E.home]

variable {y : J → Act} {s : J → Seg} {l : Dance C y (screen s)}

theorem send_onto (surj : Function.Surjective e) (s : J → Seg) (j : J → ℤ)
    (p : Pad e passive (screen (s ∘ e)) (screen s)) :
    F.send (s ∘ e) (j ∘ e) ≫ E.go p = G.send s j :=
  E.send_into p ⟨fun _ ↦ .refl _, fun _ h ↦ (h (surj _)).elim⟩

theorem send_lane (h : Spare e k) (p : Pad e passive (screen (s ∘ e)) y) (j : J → ℤ)
    (q : Lone k (send (s k) (j k)) l) :
    F.send (s ∘ e) (j ∘ e) ≫ E.go p ≫ G.fire l = G.send s j := by
  obtain ⟨g, c⟩ := Copies.nonempty (Pad.lull _) p (sends (C := C) _ (j ∘ e))
  rw [← assoc, E.send_into p c, assoc, G.fire_comp, Show.send]
  congr 2
  funext i
  change g i ≫ l i = send (s i) (j i)
  by_cases hi : i = k
  · subst i
    simp [(c.away k h.fresh).eqn, q.here.eqn]
  obtain ⟨r, rfl⟩ := h.exhaust i hi
  simp [(q.away _ hi).eqn, (c.at_e r).eqn]
  rfl

theorem lane_read (h : Spare e k) (p : Pad e passive (screen (s ∘ e)) y) (j : J → ℤ) (n : ℤ)
    (q : Lone k (send (s k) n) l) (cov : (s k).covers n) :
    E.go p ≫ G.fire l ≫ G.read s j =
      if n = j k then F.read (s ∘ e) (j ∘ e) else 0 := by
  have eq : (l.comp (reads s j)) k = if n = j k then step (p.away k h.fresh).le else 0 := by
    have t := q.here
    have a : l k = step (p.away k h.fresh).le ≫ send (s k) n := by
      simpa only [step_refl, comp_id] using t.eqn
    rw [Dance.comp, reads, a, assoc, send_read_of_covers cov]
    split
    · rw [comp_id]
    · rw [comp_zero]
  rw [Show.read, ← assoc (G.fire l), G.fire_comp]
  split
  next pos =>
    have c : Copies e (reads (s ∘ e) (j ∘ e)) (l.comp (reads s j)) := by
      constructor
      · intro i
        rw [Dance.comp, (q.away _ (h.ne i)).eqn]
        exact ⟨(p.at_e _).symm, rfl, by rw [step_refl, comp_id]; rfl⟩
      · intro i hi
        obtain rfl : i = k := by_contra fun ne ↦ hi (h.exhaust i ne)
        exact ⟨p.away _ hi, eq.trans (_root_.ite_eq_left pos)⟩
    rw [← assoc, ← E.fire p (Pad.lull _) c, assoc, E.home', Show.read]
  next neg => rw [G.fire_zero k (eq.trans (_root_.ite_eq_right neg)), zero_comp, comp_zero]

end Enlarge

theorem Stage.solo_natural (G : Stage C J) (d : J)
    (b : ∀ y, (y d).live → (G.obj y ⟶ G.obj y))
    (natural : ∀ {y z} hy hz (f : y ≤ z), G.arr f ≫ b z hz = b y hy ≫ G.arr f)
    (k : J) (ne : d ≠ k)
    {y z : J → Act} {l : Dance C y z} {r s : Act} {f : Hop C r s} (p : Lone k f l)
    (hy : (y d).live) (hz : (z d).live) :
    G.fire l ≫ b z hz = b y hy ≫ G.fire l := by
  revert hy hz
  refine Lone.elim ?_ p
  intro u hy hz
  have live (t) : (put u k t d).live := by simpa only [put_ne ne] using hy
  rw [G.fire_solo]
  exact (G.line u k).nat (G.line u k) (fun t ↦ b _ (live t))
    (fun h ↦ natural _ _ (put_le k le_rfl h)) f

theorem Enlarge.coeff {F : Show W I} {G : Show W J} (E : Enlarge e F G) (h : Spare e k)
    (i : I) (s : J → Seg)
    (b : ∀ y, (y (e i)).live → (G.obj y ⟶ G.obj y))
    (natural : ∀ {y z} hy hz (f : y ≤ z), G.arr f ≫ b z hz = b y hy ≫ G.arr f)
    (a : F.obj (screen (s ∘ e)) ⟶ F.obj (screen (s ∘ e)))
    (compat : ∀ {y} (p : Pad e passive (screen (s ∘ e)) y) hy,
      E.go p ≫ b y hy = a ≫ E.go p)
    (j u : J → ℤ) (cov : (s k).covers (j k)) :
    G.send s j ≫ b _ trivial ≫ G.read s u =
      if j k = u k then F.send (s ∘ e) (j ∘ e) ≫ a ≫ F.read (s ∘ e) (u ∘ e) else 0 := by
  obtain ⟨y, l, p, q⟩ := h.lane (C := C) s (j k)
  have hy : (y (e i)).live := by rw [p.at_e i]; trivial
  rw [← E.send_lane h p j q, assoc, assoc, ← assoc (G.fire _),
    G.solo_natural _ b natural k (h.ne i) q hy, assoc, ← assoc (E.go _),
    compat, assoc, E.lane_read h p u (j k) q cov]
  split
  · rfl
  rw [comp_zero, comp_zero]

end Cast

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
