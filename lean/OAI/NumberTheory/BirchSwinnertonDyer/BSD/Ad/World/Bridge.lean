module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.OnCloud


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open Info
variable (S : World) {X Y A B : Type}
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {l u : ℝ}

theorem dist_read (f : X → A) {s t : ℝ} (h : l ≤ u) (k : s ≤ t) :
    dist (S.read f l u) (S.read f s t) ^ 2 =
      shannon f * (u-t)^2 + (bits X - shannon f) * (l-s)^2 := by
  simp only [read_eq_blockRead]; exact S.dist_blockRead f h k

theorem dist_read_determines {f : X → A} {g : X → B} (h : l ≤ u) (d : Determines f g) :
    dist (S.read f l u) (S.read g l u) ^ 2 =
      (shannon f - shannon g) * (u-l)^2 := by
  simp only [read_eq_blockRead]; exact S.dist_blockRead_determines h d

theorem read_same (f : X → A) (t : ℝ) : S.read f t t = S.beacon X t := by
  simp only [read_eq_blockRead]; exact S.blockRead_same f t

theorem read_id (h : l ≤ u) : S.read (@id X) l u = S.beacon X u := by
  simp only [read_eq_blockRead]; exact S.blockRead_id h

theorem read_const (a : A) (h : l ≤ u) :
    S.read (fun _ : X => a) l u = S.beacon X l := by
  simp only [read_eq_blockRead]; exact S.blockRead_const a h

theorem read_pre (f : X → A) (e : Y ≃ X) (h : l ≤ u) :
    S.read (fun a => f (e a)) l u = e.symm ◂ₛ S.read f l u := by
  simp only [read_eq_blockRead]; exact S.blockRead_pre f e h

theorem read_prod (f : X → A) (g : Y → B) (h : l ≤ u) :
    S.read (Prod.map f g) l u = S.read f l u ⊗ₛ S.read g l u := by
  simp only [read_eq_blockRead]; exact S.blockRead_prod f g h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
