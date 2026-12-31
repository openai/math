module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.WingsSpec

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open Filter Set

variable {d : ℕ}

namespace Plant

/-- Crop to a smaller cube. Only changes declared request (radius
and removing throughs and legs), not the column or plaque maps. -/
def crop (P : Plant d) (a : ℝ) : Plant d :=
  { P with req := ⟨∅, ∅, ∅, a⟩ }

open scoped Topology

/-- Matching and sensitivity even on a small cube. Use `Rich.paired` as usual
on the crops: all root evaluations are unchanged; but the resulting solutions
even satisfy ‖X‖ < a. They are solutions for the full plant(s); see the
`of_crop` lemmas below. -/
structure Focus (P : Plant d) (a : ℝ) (K : Set ℝ) (k : ℕ) : Prop where
  rich : ∃ η, Match.Rich (P.crop a) K η
  rank : ∃ J : Fin 3 → Detect.Join d, ∀ᶠ p in 𝓝 P.p,
    (∀ j, (J j).At P k p ∧ ‖(J j).X (p, 0)‖ < a) ∧ Detect.Rank P J p

end Plant

/-- Return and scattering on a common section. -/
structure Main : Prop where
  passage : PassageSpec
  roots : Match.RootSpec
  reservation : Detect.Reservation
  wings : Wing.Contract
  installFocused :
    ∃ C : ℕ, 0 < C ∧ ∃ radix : ℕ → ℕ, Tendsto radix atTop atTop ∧
    ∀ {d}, d = 2 ∨ d = 3 →
    ∀ {k N}, 12 ≤ k → 10 ≤ N →
    ∀ q : SyncReq d, q.Valid → ∀ room : ℝ,
    ∀ᶠ n in atTop,
      ∀ m : Mass (Fin 3), m.Pos → m.total = 1 → Monotone m →
      ∀ K, IsCompact K → K ⊆ Ioi 0 →
      ∀ {ε : ℝ}, 0 < ε → ∀ a, 0 < a → a ≤ q.radius →
        ∃ P : Plant d,
          P.req = q ∧ P.radix = radix n ∧ room < P.room ∧ P.error < ε ∧
          P.p.mass = m ∧ P.p.1 < ε ∧ (∃ j : ℚ, P.p.1 = j) ∧
          P.Focus a K k ∧
          P.Nested ∧ P.Valid k N C ∧ P.Fast ∧ (∃ η, Match.Rich P K η) ∧ P.Sensitive k N

/-- Forget the focus assertion. -/
theorem Main.installNested (h : Main) :
    ∃ C : ℕ, 0 < C ∧ ∃ radix : ℕ → ℕ, Tendsto radix atTop atTop ∧
    ∀ {d}, d = 2 ∨ d = 3 →
    ∀ {k N}, 12 ≤ k → 10 ≤ N →
    ∀ q : SyncReq d, q.Valid → ∀ room : ℝ,
    ∀ᶠ n in atTop,
      ∀ m : Mass (Fin 3), m.Pos → m.total = 1 → Monotone m →
      ∀ K, IsCompact K → K ⊆ Ioi 0 →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ P : Plant d,
          P.req = q ∧ P.radix = radix n ∧ room < P.room ∧ P.error < ε ∧
          P.p.mass = m ∧ P.p.1 < ε ∧ (∃ j : ℚ, P.p.1 = j) ∧
          P.Nested ∧ P.Valid k N C ∧ P.Fast ∧ (∃ η, Match.Rich P K η) ∧ P.Sensitive k N := by
  obtain ⟨C, cp, radix, grow, use⟩ := h.installFocused
  refine ⟨C, cp, radix, grow, ?_⟩
  intro d hd k N hk hN q hq room
  filter_upwards [use hd hk hN q hq room] with n hn
  intro m hm total ord K compact sub ε pos
  obtain ⟨P, req, radix', big, small, mass, spin, rat, _, good⟩ :=
    hn m hm total ord K compact sub pos q.radius hq.pos le_rfl
  exact ⟨P, req, radix', big, small, mass, spin, rat, good⟩

variable {P : Plant d} {a : ℝ}

namespace Match

private theorem hyperEnd {s b rule z η e}
    (h : HyperEnd (P.crop a) s b rule z η e) (ha : a ≤ P.R) :
    HyperEnd P s b rule z η e :=
  { h with valid := { h.valid with narrow := h.valid.narrow.trans_le ha } }

theorem HyperPair.of_crop {Q : Plant d} {a' : ℝ} {s r b c rule rule' w v z η i j e e' t}
    (h : HyperPair (P.crop a) (Q.crop a') s r b c rule rule' w v z η i j e e' t)
    (ha : a ≤ P.R) (ha' : a' ≤ Q.R) :
    HyperPair P Q s r b c rule rule' w v z η i j e e' t :=
  { h with left := hyperEnd h.left ha, right := hyperEnd h.right ha' }

private theorem onPlaque {C : Branch d} {b H x}
    (h : C.OnPlaque (P.crop a) b H x) (ha : a ≤ P.R) :
    C.OnPlaque P b H x :=
  ⟨h.1.trans_le ha, h.2⟩

theorem SamePassage.of_crop {s b e} (h : SamePassage (P.crop a) s b e) (ha : a ≤ P.R) :
    SamePassage P s b e := by
  obtain ⟨H, hw, hs, C, K, hc, hp, he⟩ := h
  exact ⟨H, hw, hs, C, K, hc, fun x hx => onPlaque (hp x hx) ha, he⟩

theorem ParaPair.of_crop {s η H A B x y} (h : ParaPair (P.crop a) s η H A B x y)
    (ha : a ≤ P.R) : ParaPair P s η H A B x y :=
  { h with
    send := { h.send with valid := onPlaque h.send.valid ha }
    recv := { h.recv with valid := onPlaque h.recv.valid ha } }

end Match

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
